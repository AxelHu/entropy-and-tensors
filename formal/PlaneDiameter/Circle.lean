import PlaneDiameter.Dented

/-! A least enclosing disk exists; every proposed center has a witness at the least radius. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

structure LeastDisk (x : ι → ℂ) (c : ℂ) (r : ℝ) : Prop where
  mem : ∀ i, dist c (x i) ≤ r
  opt : ∀ z : ℂ, ∃ i, r ≤ dist z (x i)

lemma least_disk {x : ι → ℂ} [Nonempty ι] (hx : ∀ i j, dist (x i) (x j) ≤ 1) :
    ∃ c r, LeastDisk x c r := by
  let o := Classical.arbitrary ι
  let S := Metric.closedBall (x o) 1 ×ˢ Set.Icc (0:ℝ) 1
  let A := ⋂ i, {p : ℂ × ℝ | dist p.1 (x i) ≤ p.2}
  have ha : IsClosed A := isClosed_iInter fun i =>
    isClosed_le (continuous_fst.dist continuous_const) continuous_snd
  have hs : IsCompact S := (isCompact_closedBall (x o) 1).prod isCompact_Icc
  have hn : (S ∩ A).Nonempty := by
    refine ⟨(x o,1), ⟨?_,?_,?_⟩,Set.mem_iInter.mpr (fun i => hx o i)⟩
    · simp
    · exact zero_le_one
    · exact le_rfl
  obtain ⟨⟨c,r⟩,hp,ho⟩ := (hs.inter_right ha).exists_isMinOn hn continuous_snd.continuousOn
  refine ⟨c,r,fun i => Set.mem_iInter.mp hp.2 i,fun z => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => dist z (x i))
    Finset.univ_nonempty
  refine ⟨i,?_⟩
  rcases le_total 1 (dist z (x i)) with h|h
  · exact le_trans hp.1.2.2 h
  have hl (j : ι) : dist z (x j) ≤ dist z (x i) := hi j (Finset.mem_univ _)
  exact ho (show (z,dist z (x i)) ∈ S ∩ A from
    ⟨⟨Metric.mem_closedBall.mpr ((hl o).trans h),dist_nonneg,h⟩,Set.mem_iInter.mpr hl⟩)

lemma Law.inhabits {p : ι → ℝ} (hp : Law p) : Nonempty ι := by
  by_contra! he
  have h := hp.sum
  simp at h
