import PlaneDiameter.Mix

/-! Barycentric interpolation with a controlled quadratic remainder. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma Law.pull {w : κ → ℝ} (hw : Law w) {f : κ → ℝ} {x : ℝ}
    (h : avg w f = x) : ∑ k, w k * (f k-x) = 0 := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.sum,one_mul]
  exact sub_eq_zero.mpr h

lemma tangent_mean {w : κ → ℝ} (hw : Law w) {f : κ → ℝ} {x C : ℝ}
    (h : avg w f = x) (z v : E) (g : κ → E)
    (hc : ∀ k, ‖g k-z-(f k-x) • v‖ ≤ C*(f k-x)^2) :
    dist z (∑ k, w k • g k) ≤ C * avg w (fun k => (f k-x)^2) := by
  rw [dist_comm,dist_eq_norm]
  have ht := hw.avg_scaled (f:=fun k => g k-z-(f k-x) • v)
  simp only [smul_sub,smul_smul,sum_sub_distrib,← sum_smul,hw.sum,one_smul,
    hw.pull h,zero_smul,sub_zero] at ht
  apply ht.trans
  unfold avg
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hc k) (hw.pos k)

lemma popoviciu {w : κ → ℝ} (hw : Law w) {f : κ → ℝ} {x a b : ℝ}
    (h : avg w f = x) (hn : ∀ k, f k ∈ Icc a b) :
    avg w (fun k => (f k-x)^2) ≤ (x-a)*(b-x) := by
  rw [← mul_one ((x-a)*(b-x)), ← hw.sum]
  have id := hw.pull h
  calc
    _ ≤ ∑ k, w k * ((x-a)*(b-x)+(a+b-2*x)*(f k-x)) := by
      apply sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (hw.pos k)
      nlinarith [mul_nonneg (sub_nonneg.mpr (hn k).1) (sub_nonneg.mpr (hn k).2)]
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,mul_left_comm (w _),← mul_sum]
      rw [id]
      ring
