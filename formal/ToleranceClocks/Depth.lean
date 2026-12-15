import ToleranceClocks.Basin

/-! Distance to a compact convex set; an empty target is assigned the constant one. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] {C : Set E}
open Metric

def depth (C : Set E) (x : E) :=
  if C.Nonempty then infDist x C else (1 : ℝ)

lemma depth_zero {x : E} (h : x ∈ C) : depth C x = 0 := by
  rw [depth,if_pos (show C.Nonempty from ⟨x,h⟩),infDist_zero_of_mem h]

lemma depth_pos (hc : IsCompact C) {x : E} (h : x ∉ C) : 0 < depth C x := by
  unfold depth
  split
  next hn =>
    obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hn x
    rw [he]
    exact dist_pos.mpr (fun e => h (e.symm ▸ hy))
  exact zero_lt_one

lemma depth_cont (C : Set E) : Continuous (depth C) := by
  unfold depth
  by_cases he : C.Nonempty
  · simpa only [if_pos he] using continuous_infDist_pt C
  simp only [if_neg he]
  exact continuous_const

lemma depth_convex [NormedSpace ℝ E] (hc : IsCompact C) (hv : Convex ℝ C) :
    ConvexOn ℝ Set.univ (depth C) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hs
  by_cases he : C.Nonempty
  swap
  · simp only [depth,if_neg he,smul_eq_mul,mul_one]
    exact hs.symm.le
  obtain ⟨u,hu,eu⟩ := hc.exists_infDist_eq_dist he x
  obtain ⟨v,hv',ev⟩ := hc.exists_infDist_eq_dist he y
  simp only [depth,if_pos he,smul_eq_mul,eu,ev]
  apply le_trans (infDist_le_dist_of_mem (hv hu hv' ha hb hs))
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,
    show a • x + b • y - (a • u + b • v) = a • (x-u) + b • (y-v) by
      rw [smul_sub,smul_sub,add_sub_add_comm]]
  simpa only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] using
    norm_add_le (a • (x-u)) (b • (y-v))

end ToleranceClocks
