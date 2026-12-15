import PlaneDiameter.Nodes

/-! Uniform stability from the finite comparisons. The first interval abuts the proposed extremizer. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma stamp_cover {m : ℕ} {θ : ℝ} (h0 : 0 < θ) (hm : θ ≤ stamp m) :
    ∃ n : ℕ, n+1 ≤ m ∧ θ ∈ Icc (stamp n) (stamp (n+1)) := by
  induction m with
  | zero => norm_num [stamp] at hm; linarith
  | succ m ih =>
    by_cases hc : θ ≤ stamp m
    · obtain ⟨n,hn,ht⟩ := ih hc
      exact ⟨n,by omega,ht⟩
    · exact ⟨m,le_rfl,le_of_not_ge hc,hm⟩

lemma stamp_cost (n : ℕ) (θ : ℝ) :
    (θ-stamp n)*(stamp (n+1)-θ) ≤ θ/500 := by
  unfold stamp
  push_cast
  linarith [sq_nonneg (θ-(n:ℝ)*(n+1)/500)]

theorem uniform_price {M θ : ℝ} {k : Param}
    (ht : Tests) (hc : Limit core M) (hk : Triangle k)
    (h1 : 0 ≤ θ) (h2 : θ ≤ stamp 28) :
    Limit (trace k θ) (M-θ/6000) := by
  intro J _ p hp x hx
  rcases eq_or_lt_of_le h1 with he|he
  · rw [← he,zero_trace] at hx
    simpa only [← he,zero_div,sub_zero] using hc p hp x hx
  obtain ⟨n,hn,hθ⟩ := stamp_cover he h2
  have hg := phase_bracket hk (stamp_range (show n ≤ 28 by omega)).1
    (stamp_range hn).2 (stamp_mono n) hθ (price_node ht hc hk (by omega)) (price_node ht hc hk hn)
    p hp x hx
  unfold gain at hg
  linarith [stamp_cost n θ]

lemma radius_deficit {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) π) :
    1/Real.sqrt 3 - radius (beta θ) ≤ θ/18 := by
  rw [← radius_circ]
  have h := (abs_le.mp (radius_lip (beta_ok hθ)
    (show phase (π/6) from ⟨by positivity,le_rfl⟩))).2
  unfold beta at *
  rw [abs_of_nonneg (by linarith [hθ.1] : 0 ≤ π/6 - (π-θ)/6)] at h
  linarith
