import PlanarStar.Condense

/-! Exact positivity certificate. This calculation uses Lean's
trusted reduction of closed integer numerals, not native_decide.
The degree and digit-size implications are proved separately. -/
namespace PlanarStar
set_option maxRecDepth 36000
set_option maxHeartbeats 0
set_option exponentiation.threshold 500000
def radix : Nat := 2^384
def slots : Nat := 47*35*115
def mask : Nat := (radix / 2) * ((radix^slots - 1)/(radix-1))

theorem exact_sign :
    0 < checkdet 384 47 35 ∧ (checkdet 384 47 35).toNat &&& mask = 0 := by
  decide +kernel

end PlanarStar
