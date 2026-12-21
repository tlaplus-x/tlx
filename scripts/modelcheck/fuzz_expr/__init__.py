"""Expression fuzzing library: typed random TLA+ expressions and the TLC-vs-tlx
differential campaign.

The harness discovers modules recursively (HARNESS-13): the package marker lets
the mode lint, the cloud upload, staged-test discovery and the verify overlay find
the modules in here without changing that glue. Each responsibility lives in one
module: ``exprtypes``/``node`` define the expression language, ``generation``
produces expressions, ``hetero`` holds the deterministic semantic probes and the
classifier for the documented TLC function-comparison defect, ``shrink`` minimizes
a discrepancy, ``render`` and ``serializer`` turn expressions and run results into
text, ``runner`` executes TLC and tlx, and ``campaign`` drives the fuzzing loop.
"""
