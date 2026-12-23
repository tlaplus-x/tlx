"""End-to-end provider request deadlines used by SSH recovery."""
import contextlib, io
import concurrent.futures
import subprocess
import sys
import threading
import time
from pathlib import Path
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from cloud import cloud_aliyun, cloud_aws, cloud_tencent
from cloud import config as cloud_config
from cloud import transport, allowlist
from cloud import transport as cloud_transport
from cloud import staging as cloud_staging
import testkit


class RequestDeadline(unittest.TestCase):
    def test_cli_timeout_is_capped_by_the_repair_deadline(self):
        clock = testkit.FakeClock()
        with cloud_config.bound(20, now=clock), mock.patch.object(transport.subprocess, 'run') as run:
            run.return_value = subprocess.CompletedProcess([], 0, '{}', '')
            transport.capture_json(['tccli', 'vpc', 'Describe'], env={}, missing='missing', error=RuntimeError)
        self.assertEqual(run.call_args.kwargs['timeout'], 20)

    def test_expired_deadline_starts_no_provider_cli(self):
        with cloud_config.bound(0, now=lambda: 1), mock.patch.object(transport.subprocess, 'run') as run:
            with self.assertRaises(TimeoutError):
                transport.capture_json(['tccli', 'vpc', 'Describe'], env={}, missing='missing', error=RuntimeError)
        run.assert_not_called()

    def test_deadline_is_thread_local_and_nested_bounds_only_shrink(self):
        with cloud_config.bound(20, now=lambda: 0):
            self.assertEqual(cloud_config.remaining(120), 20)
            with cloud_config.bound(50, now=lambda: 0):
                self.assertEqual(cloud_config.remaining(120), 20)
            with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
                self.assertEqual(pool.submit(cloud_config.remaining, 120).result(timeout=5), 120)
        self.assertEqual(cloud_config.remaining(120), 120)

    def test_sdk_client_recomputes_budget_before_every_call(self):
        clock = testkit.FakeClock()
        budgets = []
        client = mock.Mock()
        proxy = cloud_config.Client(lambda budget: (budgets.append(budget), client)[1])
        with cloud_config.bound(20, now=clock):
            proxy.describe_instances(InstanceIds=['instance-test'])
            clock.advance(15)
            proxy.describe_instances(InstanceIds=['instance-test'])
            clock.advance(5)
            with self.assertRaises(TimeoutError):
                proxy.describe_instances(InstanceIds=['instance-test'])
        self.assertEqual(budgets, [20, 5])
        self.assertEqual(client.describe_instances.call_count, 2)

    def test_repair_calls_are_in_the_same_deadline_context(self):
        clock = testkit.FakeClock()
        provider = mock.Mock()
        seen = []
        def state(m):
            seen.append(cloud_config.remaining(120))
            clock.advance(160)
            return 'running'
        provider.instance_state.side_effect = state
        m = transport.Machine(provider, cloud_config.Offer(1, 'r', 'z', 't', 16))
        m.id, m.dead_at = 'instance-test', 400
        access = allowlist.SshAccess(provider, m, ['203.0.113.1'], now=clock, sleep=clock.sleep)
        with mock.patch.object(time, 'time', return_value=0), \
             mock.patch.object(allowlist, 'warning'), mock.patch.object(allowlist, 'log'):
            result = access.run(mock.Mock(return_value=subprocess.CompletedProcess([], 255, '', 'Operation timed out')),
                                ['ssh', 'host', 'install packages'])
        self.assertEqual(seen, [120])
        provider.public_ips.assert_not_called()
        provider.allow_ssh.assert_not_called()
        self.assertIn('attempts: 1', result.ssh_diagnosis)


class StreamDeadline(unittest.TestCase):
    def test_ssh_forwards_the_callers_monotonic_deadline(self):
        machine = cloud_transport.Machine.__new__(cloud_transport.Machine)
        machine.ssh_cmd = mock.Mock(return_value=['ssh', 'fixture'])
        machine.run = mock.Mock(return_value=mock.Mock(returncode=0))
        machine.ssh('true', deadline=123)
        self.assertEqual(machine.run.call_args.kwargs['ssh_deadline'], 123)

    def test_result_probe_cannot_run_into_the_fetch_reserve(self):
        clock = testkit.FakeClock()
        machine = mock.Mock(dead_at=500.0, env={}, access=None, id='fixture-instance')
        machine.ssh_cmd.return_value = ['ssh', 'fixture']
        machine.ssh.side_effect = [mock.Mock(), mock.Mock(returncode=0, stdout='0')]
        with mock.patch.object(cloud_staging.subprocess, 'Popen') as child, \
             mock.patch.object(cloud_staging, 'log'), mock.patch.object(time, 'monotonic', return_value=1000):
            child.return_value.stdout = iter([])
            cloud_staging.run_remote_verify(machine, ['true'], now=clock, sleep=clock.sleep)
        self.assertEqual(machine.ssh.call_args.kwargs.get('deadline'), 1200)
        self.assertEqual(machine.ssh.call_args_list[0].kwargs.get('deadline'), 1200)

    def test_stream_timer_is_bounded_and_cancelled_before_result_probe(self):
        clock = testkit.FakeClock()
        machine = mock.Mock(dead_at=500.0, env={}, access=None, id='fixture-instance')
        machine.ssh_cmd.return_value = ['ssh', 'fixture']
        machine.ssh.side_effect = [mock.Mock(), mock.Mock(returncode=0, stdout='0')]
        with mock.patch.object(cloud_staging.subprocess, 'Popen') as child, \
             mock.patch.object(threading, 'Timer') as timer, mock.patch.object(cloud_staging, 'log'):
            child.return_value.stdout = iter([])
            cloud_staging.run_remote_verify(machine, ['true'], now=clock, sleep=clock.sleep)
        timer.assert_called_once()
        self.assertEqual(timer.call_args.args[0], 200)
        timer.return_value.start.assert_called_once()
        timer.return_value.cancel.assert_called_once()

class ProviderClock(testkit.GuardedTestCase):
    def setUp(self):
        self.enterContext(mock.patch.object(__import__("cloud.cloud_aliyun", fromlist=["cloud_identity"]), "cloud_identity",
                                            return_value={"arn": "a", "profile": "p"}))
        self.enterContext(mock.patch.object(__import__("cloud.cloud_aws", fromlist=["cloud_identity"]), "cloud_identity",
                                            return_value={"account": "1", "profile": "p"}))
        self.enterContext(mock.patch.object(__import__("cloud.cloud_tencent", fromlist=["cloud_identity"]), "cloud_identity",
                                            return_value={"arn": "a", "profile": "p", "selfterm_role": ""}))

    def test_provider_polling_uses_its_clock_and_stops_at_a_deadline(self):
        aliyun = cloud_aliyun.AliyunProvider()
        aliyun.clock = testkit.FakeClock()
        m = mock.Mock(region="cn-hangzhou", id="i-1")
        aliyun.describe = mock.Mock(side_effect=[{"Status": "Pending"}, {"Status": "Pending"},
                                                 {"Status": "Running", "PublicIpAddress": {"IpAddress": ["192.0.2.1"]}}])
        aliyun.wait_ready(m)
        self.assertEqual((m.ip, aliyun.clock.sleeps), ("192.0.2.1", [3.0, 3.0]))
        tencent = cloud_tencent.TencentProvider()
        tencent.clock = testkit.FakeClock()
        tencent.describe = mock.Mock(side_effect=[{"InstanceState": "PENDING"},
                                                   {"InstanceState": "RUNNING", "PublicIpAddresses": ["192.0.2.2"]}])
        tencent.wait_ready(m)
        self.assertEqual((m.ip, tencent.clock.sleeps), ("192.0.2.2", [3.0]))
        aws = cloud_aws.AwsProvider()
        aws.clock = testkit.FakeClock()
        ec2 = mock.Mock()
        ec2.describe_instances.side_effect = [
            {"Reservations": [{"Instances": [{"State": {"Name": "pending"}}]}]},
            {"Reservations": [{"Instances": [{"State": {"Name": "running"}, "PublicIpAddress": "192.0.2.3"}]}]},
        ]
        with mock.patch.object(aws, "ec2", return_value=ec2):
            aws.wait_ready(m)
        self.assertEqual((m.ip, aws.clock.sleeps), ("192.0.2.3", [3.0]))
        aliyun.clock = testkit.FakeClock()
        aliyun.describe = mock.Mock(return_value={"Status": "Pending"})
        with cloud_config.bound(10, now=aliyun.clock), self.assertRaises(TimeoutError):
            aliyun.wait_ready(m)
        for provider, states in ((aliyun, {"Status": "Stopped"}),
                                 (tencent, {"InstanceState": "LAUNCH_FAILED"})):
            provider.clock = testkit.FakeClock()
            provider.describe = mock.Mock(return_value=states)
            with self.assertRaises(cloud_config.InfraError):
                provider.wait_ready(m)
            self.assertEqual(provider.clock.sleeps, [])


class TerminateDeadline(testkit.GuardedTestCase):
    def setUp(self):
        self.enterContext(mock.patch.object(__import__("cloud.cloud_aliyun", fromlist=["cloud_identity"]), "cloud_identity",
                                            return_value={"arn": "a", "profile": "p"}))
        self.enterContext(mock.patch.object(__import__("cloud.cloud_tencent", fromlist=["cloud_identity"]), "cloud_identity",
                                            return_value={"arn": "a", "profile": "p", "selfterm_role": ""}))

    def test_aliyun_terminate_honors_the_callers_deadline_and_leaves_a_leftover(self):
        p = cloud_aliyun.AliyunProvider()
        p.clock = testkit.FakeClock()
        p.describe = mock.Mock(return_value={"Status": "Running"})
        p.terminate_hint = mock.Mock(return_value="terminate it")
        m = mock.Mock(id="i-1", region="cn-hangzhou")
        out = io.StringIO()
        with mock.patch.object(cloud_aliyun, "aliyun", return_value={}), contextlib.redirect_stdout(out):
            ok = cloud_transport.terminate_until_gone(p, m, deadline=2,
                                                      monotonic=p.clock, sleep=p.clock.sleep)
        self.assertFalse(ok)
        self.assertIn("LEFTOVER INSTANCE i-1", out.getvalue())
        self.assertLessEqual(p.describe.call_count, 2)
        self.assertLessEqual(p.clock.now, 2.5)

    def test_tencent_terminate_honors_the_callers_deadline_and_leaves_a_leftover(self):
        p = cloud_tencent.TencentProvider()
        p.clock = testkit.FakeClock()
        p.describe = mock.Mock(return_value={"InstanceState": "SHUTDOWN"})
        p.terminate_hint = mock.Mock(return_value="terminate it")
        m = mock.Mock(id="ins-1", region="ap-shanghai")
        out = io.StringIO()
        with mock.patch.object(cloud_tencent, "tccli", return_value={}), contextlib.redirect_stdout(out):
            ok = cloud_transport.terminate_until_gone(p, m, deadline=2,
                                                      monotonic=p.clock, sleep=p.clock.sleep)
        self.assertFalse(ok)
        self.assertIn("LEFTOVER INSTANCE ins-1", out.getvalue())
        self.assertLessEqual(p.describe.call_count, 3)
        self.assertLessEqual(p.clock.now, 4.5)


if __name__ == '__main__':
    unittest.main()
