import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The run charge and endpoint recurrence of Section 3. -/
namespace SmoothScales

theorem run_charge (H P k R : ℝ) (hk : 0 < k) (hh : 0 ≤ H)
    (grow : (2*k+3)*H-H ≤ R) (charge : P ≤ R+2*H) :
    P ≤ (1+1/k)*R := by
  field_simp
  linarith [mul_le_mul_of_nonneg_left charge hk.le]

/-- alpha = 1/(D-1), so D=(1+alpha)/alpha and gamma/D=alpha²(1+alpha). -/
theorem endpoint {a j S m n err : ℝ} (ha : 0 < a) (hj : 1 < j)
    (hn : 0 ≤ n)
    (bill : (j-1)*n+S ≤ ((1+a)/a)*j*m+err)
    (vis : a*(1+a)^2/(j-1) ≤ a) :
    let g := a*(1+a)^2
    let c := a-g/j
    let b := a-g/(j-1)
    let r := a-a^2*(1+a)/(j-1)
    r*(S+c*n) ≤ j*((S+m+b*m)-(S+c*n)) + r*err := by
  dsimp only
  let g := a*(1+a)^2
  let c := a-g/j
  let b := a-g/(j-1)
  let r := a-a^2*(1+a)/(j-1)
  have hj₀ : 0 < j := by linarith
  have hj₁ : 0 < j-1 := by linarith
  have hg : 0 ≤ g := mul_nonneg ha.le (sq_nonneg _)
  have hb : 0 ≤ b := sub_nonneg.mpr vis
  have hc : c ≤ a := sub_le_self _ (div_nonneg hg hj₀.le)
  have hr : r ≤ a := sub_le_self _
    (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hj₁.le)
  have e₁ : r*((1+a)/a) = 1+b := by
    unfold r b g
    field_simp
    ring
  have e₂ : r*(j-1)-j*c = a^2 := by
    unfold r c g
    field_simp
    ring
  have hp : 0 ≤ r := by
    apply nonneg_of_mul_nonneg_left (b := (1+a)/a)
    · rw [e₁]; linarith
    · exact div_pos (by linarith) ha
  have hrc : r*c ≤ a^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hc hp, mul_le_mul_of_nonneg_right hr ha.le]
  change r*(S+c*n) ≤ j*((S+m+b*m)-(S+c*n)) + r*err
  linarith only [mul_le_mul_of_nonneg_left bill hp,
    mul_le_mul_of_nonneg_right hrc hn, congrArg (fun z => z*j*m) e₁,
    congrArg (fun z => z*n) e₂]

end SmoothScales
