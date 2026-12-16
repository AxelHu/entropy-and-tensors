import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tilted label and the anisotropic budget of Section 5. -/
namespace PlanarVariational

/-- Cancellation of the translation of the tail in the height taken
at a fixed horizontal anchor, including signed coefficients. -/
theorem centered_height (a b c s u v w z t : ℝ) :
    v+s*a*w+b*z+(s+c*t)*(u-a*w) = v+s*u+b*z+c*t*(u-a*w) := by
  ring

/-- In the diagonal case all four costs in the entropy minimum
give the dimension bound. The tolerance E absorbs jumps and rounding.
After clearing A*B the total dimension error is at most 2*E/A. -/
theorem anisotropic {A B d I h x y E : ℝ}
    (ha : 0 ≤ A) (hab : A ≤ B) (he : 0 ≤ E)
    (i₁ : (d-1)*A ≤ I+E) (i₂ : I ≤ A+E)
    (hx : I ≤ x+E) (hy : (d-1)*B ≤ y+E)
    (hh : d*A*B ≤ A*h+(B-A)*I+A*E)
    (hxy : h ≤ x+y) :
    d*A*B ≤ (B-A)*min x A + A*min (min h (B+x)) (min (A+y) (A+B)) + 2*E*B := by
  let z := min x A
  have hb := ha.trans hab
  have ez : I ≤ z + E := by
    unfold z
    rcases min_choice x A with h | h <;> rw [h] <;> assumption
  have pa := mul_le_mul_of_nonneg_left ez (sub_nonneg.mpr hab)
  have pb := mul_le_mul_of_nonneg_left i₁ hb
  have pc := mul_le_mul_of_nonneg_left ez hb
  have base : d*A*B ≤ (B-A)*z + A*h + 2*E*B := by
    linarith only [hh,pa,mul_nonneg he hb]
  have cap : d*A*B ≤ (B-A)*z + A*(B+z) + 2*E*B := by
    linarith only [pb,pc]
  change d*A*B ≤ (B-A)*z + A*_ + _
  rcases min_choice (min h (B+x)) (min (A+y) (A+B)) with e | e <;> rw [e]
  · rcases min_choice h (B+x) with f | f <;> rw [f]
    · exact base
    · linarith only [cap,mul_le_mul_of_nonneg_left (show z ≤ x from min_le_left _ _) ha]
  · rcases min_choice (A+y) (A+B) with f | f <;> rw [f]
    · rcases le_total x A with hxA | hAx
      · linarith only [base,mul_le_mul_of_nonneg_left
          (show h ≤ A+y by linarith only [hxA,hxy]) ha]
      · have hz : z = A := min_eq_right hAx
        rw [hz]
        linarith only [mul_le_mul_of_nonneg_left hy ha, mul_nonneg he hb,
          mul_le_mul_of_nonneg_left hab he]
    · linarith only [cap,mul_le_mul_of_nonneg_left (show z ≤ A from min_le_right _ _) ha]

end PlanarVariational
