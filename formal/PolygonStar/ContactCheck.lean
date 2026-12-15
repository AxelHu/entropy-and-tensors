import PolygonStar.Contact
/-! Five leading minors, all checked by Lean's kernel. -/
namespace PolygonStar.Contact
set_option maxRecDepth 48000
set_option maxHeartbeats 0
set_option exponentiation.threshold 500000
lemma signs : ∀ i : Fin 5, Good (check coeff i) := by
  decide +kernel

theorem leading {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (i : ℕ) (hi : i < 5) :
    0 < (base coeff x y (i+1)).det :=
  minor_pos hi coeff budget (signs ⟨i,hi⟩) hx hy

end PolygonStar.Contact
