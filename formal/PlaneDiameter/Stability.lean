import PlaneDiameter.Discount

/-! Mean-distance stability for arbitrary finite labelled clouds, conditional only on the numerical tests. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def defect (r : ℝ) := π - 6 * Real.arccos (1/(2*r))

lemma radius_back {θ : ℝ} (h : θ ∈ Set.Icc (0:ℝ) π) : defect (radius (beta θ)) = θ := by
  have hb := beta_ok h
  have hh := cos_near hb
  have e : 1/(2*radius (beta θ)) = Real.cos (beta θ) := by
    have hp : 0 < Real.cos (beta θ) := by linarith
    rw [radius]
    field_simp
  rw [defect,e,Real.arccos_cos hb.1 (by linarith [hb.2,Real.pi_pos])]
  unfold beta
  ring

lemma jung {x : ι → ℂ} {r : ℝ} {c : ℂ} (hx : ∀ i j, dist (x i) (x j) ≤ 1)
    (hc : LeastDisk x c r) : r ≤ 1 / Real.sqrt 3 := by
  rcases le_or_gt r (1/2) with h|h
  · rw [←radius_circ]
    exact h.trans (radius_range (show phase (π/6) from ⟨by positivity,le_rfl⟩)).1
  obtain ⟨θ,hθ,he,_⟩ := alignment hx hc h
  rw [he]
  exact (le_abs_self _).trans (radius_up (beta_ok (Set.Ico_subset_Icc_self hθ)))

theorem stability {x : ι → ℂ} {p : ι → ℝ} {M r : ℝ} {c : ℂ}
    (ht : Tests) (hm : Limit reuleaux M) (hp : Law p) (hx : ∀ i j, dist (x i) (x j) ≤ 1)
    (hc : LeastDisk x c r) (hr : 1/2 ≤ r) :
    pair p (dm x) ≤ M - defect r/6000 ∧
    M - defect r/6000 ≤ M - 3/1000 * (1 / Real.sqrt 3 - r) := by
  have hs : Limit core M := ref_price hm
  rcases hr.eq_or_lt with he|he
  · have hl := small_price ht hs hp (c:=c) (x:=x) (fun i => by linarith [hc.mem i])
    rw [← he,defect]
    norm_num [Real.arccos_one]
    have hb := radius_deficit (show π ∈ Set.Icc (0:ℝ) π from ⟨Real.pi_pos.le,le_rfl⟩)
    norm_num [beta,radius] at hb
    constructor <;> linarith [Real.pi_lt_d2]
  obtain ⟨θ,hθ,heq,hq⟩ := disk_defect ht hs hp hx hc he
  rw [heq,radius_back (Set.Ico_subset_Icc_self hθ)]
  exact ⟨hq,by linarith [radius_deficit (Set.Ico_subset_Icc_self hθ)]⟩

theorem diameter {x : ι → ℂ} {p : ι → ℝ} {M : ℝ}
    (ht : Tests) (hm : Limit reuleaux M) (hp : Law p) (hx : ∀ i j, dist (x i) (x j) ≤ 1) :
    pair p (dm x) ≤ M := by
  letI := hp.inhabits
  obtain ⟨c,r,hc⟩ := least_disk hx
  rcases le_total r (1/2) with h|h
  · have hl := small_price ht (ref_price hm) hp (c:=c) (x:=x) (fun i => by linarith [hc.mem i])
    linarith
  obtain ⟨h₁,h₂⟩ := stability ht hm hp hx hc h
  linarith [jung hx hc]
