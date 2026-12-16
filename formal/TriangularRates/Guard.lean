import TriangularRates.Group

/-! A uniform three-guard test for the central effect of an arbitrary displacement. -/
noncomputable section
namespace TriangularRates
open Finset
open scoped Classical

def area (x₀ t₀ x₁ t₁ x₂ t₂ : ℝ) :=
  (x₁-x₀)*(t₂-t₀)-(x₂-x₀)*(t₁-t₀)

def probe (x t u v ξ τ ω : ℝ) := 2*ω+(x/2+u)*τ-(t/2+v)*ξ

def sq (a b c : ℝ) := a^2+b^2+c^2

lemma sq_nn (a b c : ℝ) : 0 ≤ sq a b c := by unfold sq; positivity

lemma two_axis {D s r u v w z : ℝ} (h : D*z = r*(v-u)-s*(w-u)) :
    D^2*z^2 ≤ 4*(s^2+r^2)*sq u v w := by
  rw [← mul_pow,h]
  have h1 : (v-u)^2 ≤ 2*sq u v w := by
    unfold sq; nlinarith [sq_nonneg (u+v),sq_nonneg w]
  have h2 : (w-u)^2 ≤ 2*sq u v w := by
    unfold sq; nlinarith [sq_nonneg (u+w),sq_nonneg v]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg s),sq_nonneg (r*(v-u)+s*(w-u))]

lemma guard_xy (x₀ t₀ x₁ t₁ x₂ t₂ x t ξ τ ω : ℝ) :
    let D := area x₀ t₀ x₁ t₁ x₂ t₂
    let S := sq (probe x t x₀ t₀ ξ τ ω) (probe x t x₁ t₁ ξ τ ω)
                 (probe x t x₂ t₂ ξ τ ω)
    D^2*(ξ^2+τ^2) ≤
      4*((x₁-x₀)^2+(x₂-x₀)^2+(t₁-t₀)^2+(t₂-t₀)^2)*S := by
  intro D S
  have hx : D^2*ξ^2 ≤ 4*((x₁-x₀)^2+(x₂-x₀)^2)*S := by
    apply two_axis
    unfold D area probe; ring
  have ht : D^2*τ^2 ≤ 4*((t₁-t₀)^2+(t₂-t₀)^2)*S := by
    apply two_axis
    unfold D area probe; ring
  linarith

lemma guard_z (x₀ t₀ x t ξ τ ω : ℝ) (hx : x^2 ≤ 1) (ht : t^2 ≤ 1) :
    ω^2 ≤ (probe x t x₀ t₀ ξ τ ω)^2 + (2+2*x₀^2+2*t₀^2)*(ξ^2+τ^2) := by
  have sq3 (a b c : ℝ) : (a+b+c)^2 ≤ 4*(a^2+b^2+c^2) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a+b-c),sq_nonneg c]
  let A := 2+2*x₀^2+2*t₀^2
  have h₁ : (x/2+x₀)^2 ≤ A := by
    unfold A; nlinarith [sq_nonneg (x/2-x₀),sq_nonneg t₀]
  have h₂ : (t/2+t₀)^2 ≤ A := by
    unfold A; nlinarith [sq_nonneg (t/2-t₀),sq_nonneg x₀]
  have h := sq3 (probe x t x₀ t₀ ξ τ ω) (-((x/2+x₀)*τ)) ((t/2+t₀)*ξ)
  have ha := mul_le_mul_of_nonneg_right h₁ (sq_nonneg τ)
  have hb := mul_le_mul_of_nonneg_right h₂ (sq_nonneg ξ)
  unfold probe at h ⊢
  unfold A at ha hb
  linarith

theorem uniform_frame (x₀ t₀ x₁ t₁ x₂ t₂ : ℝ)
    (ha : area x₀ t₀ x₁ t₁ x₂ t₂ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x t : ℝ, x^2 ≤ 1 → t^2 ≤ 1 →
      ∀ ξ τ ω : ℝ, c*sq ξ τ ω ≤
        sq (probe x t x₀ t₀ ξ τ ω) (probe x t x₁ t₁ ξ τ ω)
           (probe x t x₂ t₂ ξ τ ω) := by
  let D := area x₀ t₀ x₁ t₁ x₂ t₂
  let A := 2+2*x₀^2+2*t₀^2
  let B := 4*((x₁-x₀)^2+(x₂-x₀)^2+(t₁-t₀)^2+(t₂-t₀)^2)
  have hD : 0 < D^2 := sq_pos_of_ne_zero ha
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hp : 0 < D^2+(A+1)*B := by positivity
  refine ⟨D^2/(D^2+(A+1)*B),by positivity,?_⟩
  intro x t hx ht ξ τ ω
  let S := sq (probe x t x₀ t₀ ξ τ ω) (probe x t x₁ t₁ ξ τ ω) (probe x t x₂ t₂ ξ τ ω)
  have h₁ : D^2*(ξ^2+τ^2) ≤ B*S := guard_xy x₀ t₀ x₁ t₁ x₂ t₂ x t ξ τ ω
  have h₂ : ω^2 ≤ S + A*(ξ^2+τ^2) := by
    refine (guard_z x₀ t₀ x t ξ τ ω hx ht).trans ?_
    apply add_le_add_left
    unfold S sq
    nlinarith [sq_nonneg (probe x t x₁ t₁ ξ τ ω),sq_nonneg (probe x t x₂ t₂ ξ τ ω)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  change D^2*(ξ^2+τ^2+ω^2) ≤ S*(D^2+(A+1)*B)
  linarith [mul_le_mul_of_nonneg_left h₂ hD.le,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ A+1 by positivity)]

theorem guard_robust (x t u v e f ε ξ τ ω : ℝ) (he : e^2+f^2 ≤ ε^2) :
    (probe x t u v ξ τ ω)^2/2 - ε^2*sq ξ τ ω ≤
     (probe x t (u+e) (v+f) ξ τ ω)^2 := by
  have h : (e*τ-f*ξ)^2 ≤ ε^2*sq ξ τ ω := by
    unfold sq
    nlinarith [mul_le_mul_of_nonneg_right he
      (show 0 ≤ ξ^2+τ^2 by positivity),sq_nonneg (e*ξ+f*τ),sq_nonneg (ε*ω)]
  rw [show probe x t (u+e) (v+f) ξ τ ω = probe x t u v ξ τ ω + (e*τ-f*ξ) by
    unfold probe; ring]
  nlinarith [sq_nonneg (probe x t u v ξ τ ω+2*(e*τ-f*ξ))]

end TriangularRates
