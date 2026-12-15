import PlaneDiameter.Uniqueness

/-! Circumradius and the sharp inequality for the actual extremal problem. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma reuleaux_balls : reuleaux = ⋂ i, Metric.closedBall (vertex i) 1 := by
  ext z
  simp only [reuleaux,mem_setOf_eq,Set.mem_iInter,Metric.mem_closedBall]

theorem roundness : IsCompact reuleaux ∧ Convex ℝ reuleaux ∧ WidthOne reuleaux ∧
    (∀ x∈reuleaux, ∀ y∈reuleaux, dist x y ≤ 1) := by
  refine ⟨?_,?_,unit_width,unit_diameter⟩
  · exact (isCompact_closedBall (vertex 0) 1).of_isClosed_subset
      (by rw [reuleaux_balls]; exact isClosed_iInter fun _ => Metric.isClosed_closedBall)
      (fun _ hz => Metric.mem_closedBall.mpr (hz 0))
  · rw [reuleaux_balls]
    exact convex_iInter (fun i => convex_closedBall (vertex i) 1)

def MinDisk (X : Set ℂ) (c : ℂ) (r : ℝ) :=
  (∀ x∈X, dist c x ≤ r) ∧ ∀ d : ℂ, ∀ s : ℝ, (∀ x∈X, dist d x ≤ s) → r ≤ s

lemma circumdisk {X : Set ℂ} (hn : X.Nonempty) (hx : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) :
    ∃ c r, MinDisk X c r := by
  obtain ⟨o,ho⟩ := hn
  let S := Metric.closedBall o 1 ×ˢ Set.Icc (0:ℝ) 1
  let A := ⋂ x∈X, {p : ℂ × ℝ | dist p.1 x ≤ p.2}
  have ha : IsClosed A := isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_fst.dist continuous_const) continuous_snd
  have hs : IsCompact S := (isCompact_closedBall o 1).prod isCompact_Icc
  have hne : (S ∩ A).Nonempty := by
    exact ⟨(o,1),⟨by simp,zero_le_one,le_rfl⟩,Set.mem_iInter₂.mpr (hx o ho)⟩
  obtain ⟨⟨c,r⟩,hp,hm⟩ := (hs.inter_right ha).exists_isMinOn hne continuous_snd.continuousOn
  refine ⟨c,r,(fun x hh => Set.mem_iInter.mp (Set.mem_iInter.mp hp.2 x) hh),fun d s he => ?_⟩
  rcases le_total 1 s with h|h
  · exact le_trans hp.1.2.2 h
  exact hm (show (d,s) ∈ S ∩ A from
    ⟨⟨Metric.mem_closedBall.mpr ((he o ho).trans h),dist_nonneg.trans (he o ho),h⟩,
     Set.mem_iInter₂.mpr he⟩)

theorem main {X : Set ℂ} (ht : Tests) (hx : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hd : ∃ x∈X, ∃ y∈X, dist x y = 1) :
    ∃ c r, MinDisk X c r ∧ (1/2 ≤ r ∧ r ≤ 1/Real.sqrt 3) ∧
      price X ≤ price reuleaux - defect r/6000 ∧
      price reuleaux - defect r/6000 ≤ price reuleaux - 3/1000*(1/Real.sqrt 3 - r) := by
  obtain ⟨x,ha,y,hb,he⟩ := hd
  have hn : X.Nonempty := ⟨x,ha⟩
  obtain ⟨c,r,hc⟩ := circumdisk hn hx
  obtain ⟨z,hz⟩ := jung_plane hn hx
  have hl : 1/2 ≤ r := by linarith [dist_triangle_left x y c,hc.1 x ha,hc.1 y hb]
  have hu := hc.2 z _ hz
  exact ⟨c,r,hc,⟨hl,hu⟩,discounted ht hn hx hc.1 hl hu⟩
