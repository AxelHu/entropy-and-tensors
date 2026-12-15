import PlaneDiameter.Solid

/-! Price the small-radius case directly on the disk, with no interpolation. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma ref_price {M : ℝ} (h : Limit reuleaux M) : Limit core M :=
  fun p hp x hx => h p hp x (fun i => core_subset (hx i))

lemma small_price {x : ι → ℂ} {p : ι → ℝ} {M : ℝ} {c : ℂ}
    (ht : Tests) (hm : Limit core M) (hp : Law p)
    (hc : ∀ i, dist c (x i) ≤ 52/100) : pair p (dm x) ≤ M-3/1000 := by
  have h : budget ≤ M := ht.1.bound hm
  have hi (i : ι) : x i - c ∈ Metric.closedBall (0:ℂ) (52/100) := by
    rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm]
    exact hc i
  have hh := disk_limit (r:=52/100) (by norm_num) p hp _ hi
  have he : dm (fun i => x i-c) = dm x := by funext i j; exact dist_sub_right _ _ _
  rw [he] at hh
  apply hh.trans
  have hi' : 4*(52/100)/π ≤ 663/1000 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  unfold budget at h
  linarith

lemma small_radius {θ : ℝ} (h : θ ≤ π) (hs : stamp 28 ≤ θ) :
    radius (beta θ) ≤ 52/100 := by
  have hl : 0 ≤ beta θ := by unfold beta; linarith
  have hu : beta θ ≤ 264/1000 := by
    unfold stamp at hs
    norm_num at hs
    unfold beta
    linarith [Real.pi_lt_d2]
  have hm : 965/1000 ≤ Real.cos (beta θ) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x:=beta θ),pow_le_pow_left₀ hl hu 2]
  unfold radius
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma disk_defect {x : ι → ℂ} {p : ι → ℝ} {M r : ℝ} {c : ℂ}
    (ht : Tests) (hm : Limit core M) (hp : Law p) (hx : ∀ i j, dist (x i) (x j) ≤ 1)
    (hc : LeastDisk x c r) (hr : 1/2<r) :
    ∃ θ ∈ Set.Ico (0:ℝ) π, r = radius (beta θ) ∧ pair p (dm x) ≤ M-θ/6000 := by
  obtain ⟨θ,hθ,he,k,hk,d,hd⟩ := alignment hx hc hr
  refine ⟨θ,hθ,he,?_⟩
  rcases le_total (stamp 28) θ with h|h
  · have hs := small_price ht hm hp (x:=x) (c:=c)
      (fun i => (hc.mem i).trans (he.trans_le (small_radius hθ.2.le h)))
    linarith [hθ.2,Real.pi_lt_d2]
  have hb := beta_ok (Set.Ico_subset_Icc_self hθ)
  have hg : 0 < beta θ := by unfold beta; linarith [hθ.2]
  have hu := hull (uniform_price ht hm hk hθ.1 h) p hp
    (fun i => aligned c d (x i)) (fun i => enclosed hb hg (hd i))
  have heq : dm (fun i => aligned c d (x i)) = dm x := by
    funext i j
    exact aligned_isom _ _ _ _
  rw [heq] at hu
  exact hu
