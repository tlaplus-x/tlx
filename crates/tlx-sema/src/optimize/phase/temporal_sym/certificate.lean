theorem orbit_key_equivalent (s t : State VarId groupSizes A) :
    project sem s = project sem t ↔ EquivRule.Orbit s t :=
  ((model sem).orbit_key_equivalent s t).trans
    ⟨fun ⟨p, _, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨p, trivial, h⟩⟩
#print axioms orbit_key_equivalent
