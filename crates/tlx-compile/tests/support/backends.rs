//! Leaf backend settings matrix shared across both the consolidated
//! `integration` test binary and isolated single-file test binaries (such as
//! `fold_max_set_size`).

use tlx_compile::settings::Settings;

/// Compiled backend configurations (`ir`, `c`, and `jit` when enabled) for
/// normal or `TLX_PARANOID=1` exploration.
pub(crate) fn backends(paranoid: bool) -> Vec<(&'static str, Settings)> {
    let p = if paranoid { "1" } else { "0" };
    let ir = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" => Some("1".into()),
        "TLX_PARANOID" => Some(p.into()),
        _ => None,
    })
    .unwrap();
    let c = Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("0".into()),
        "TLX_NATIVE_SYNC" => Some("1".into()),
        "TLX_PARANOID" => Some(p.into()),
        _ => None,
    })
    .unwrap();
    #[cfg(feature = "jit")]
    {
        let jit = Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("only".into()),
            "TLX_PARANOID" => Some(p.into()),
            _ => None,
        })
        .unwrap();
        vec![("ir", ir), ("c", c), ("jit", jit)]
    }
    #[cfg(not(feature = "jit"))]
    {
        vec![("ir", ir), ("c", c)]
    }
}
