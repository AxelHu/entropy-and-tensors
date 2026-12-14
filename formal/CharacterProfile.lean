import CharacterProfile.General

/-!
The nonuniform commutator profile theorem.

* `Pairing.pressures` provides a minimal probing schedule. `Pairing.shadowLower`
  and `Pairing.shadowUpper` compare it to ranks from character detection.
* `generalUpper` bounds every subset triple using the schedule and prices.
* `generalLower` realizes every zero-free price vector, with bounded loss.
* `cover` supplies a single universal color alphabet for the latter theorem.

See the paper for the conversion to ordinary character degrees of the full group,
the quantile statement and the example of isomorphic complex group algebras.
-/
