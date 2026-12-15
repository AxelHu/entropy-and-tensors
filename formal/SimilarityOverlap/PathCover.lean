import DiagonalDimension.LawMap

/-! Disjoint selection charges all marked starts with no logarithmic loss. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

/-- Each marked date sees enough cost in its given interval, and has
bounded mean surprise in all right extensions of that interval. -/
theorem path_cover (L : ℕ → ℕ) (J p : ℕ → ℝ) (A c : ℝ) (ha : 0 ≤ A) (hc : 0 < c)
    (hj : ∀ i, 0 ≤ J i) (hp : ∀ i, 0 ≤ p i)
    (N : ℕ) (M S : Finset ℕ) (hs : S ⊆ range N)
    (fit : ∀ i ∈ M, 0 < L i ∧ Ico i (i + L i) ⊆ S)
    (cost : ∀ i ∈ M, c * L i ≤ ∑ r ∈ Ico i (i + L i), p r)
    (cap : ∀ i ∈ M, ∀ b, i + L i ≤ b → b ≤ N →
      (∑ r ∈ Ico i b, J r) ≤ A * ((b : ℝ) - i)) :
    c * (∑ i ∈ M, J i) ≤ 2 * A * ∑ r ∈ S, p r := by
  induction M using Finset.strongInductionOn generalizing S with
  | _ M ih =>
    rcases M.eq_empty_or_nonempty with eq | ne
    · rw [eq, sum_empty, mul_zero]
      exact mul_nonneg (by positivity) (sum_nonneg fun r _ => hp r)
    obtain ⟨j, hjm, hlong⟩ := M.exists_max_image L ne
    have hjp := (fit j hjm).1
    have sub := (fit j hjm).2
    let D := M.filter fun i => i < j + L j ∧ j < i + L i
    have ds : D ⊆ M := filter_subset _ _
    have dj : j ∈ D := mem_filter.mpr ⟨hjm, by omega⟩
    let U := Ico j (j + L j)
    have hrem : ∀ i ∈ M \ D, 0 < L i ∧ Ico i (i + L i) ⊆ S \ U := by
      intro i hi
      obtain ⟨hiM,hiD⟩ := mem_sdiff.mp hi
      obtain ⟨hli,inc⟩ := fit i hiM
      refine ⟨hli, fun r hr => mem_sdiff.mpr ⟨inc hr, fun hu => hiD ?_⟩⟩
      have h := mem_Ico.mp hr
      have h' := mem_Ico.mp hu
      exact mem_filter.mpr ⟨hiM, by omega⟩
    have rest := ih (M \ D) (sdiff_ssubset ds ⟨j,dj⟩) (S \ U)
      (Subset.trans sdiff_subset hs) hrem
      (fun i hi => cost i (mem_sdiff.mp hi).1)
      (fun i hi => cap i (mem_sdiff.mp hi).1)
    obtain ⟨i, hiD, hmin⟩ := D.exists_min_image id ⟨j,dj⟩
    have hiM := ds hiD
    have hli := hlong i hiM
    have hiN : i + L i ≤ N := by
      obtain ⟨hlt,hsub⟩ := fit i hiM
      have f := mem_range.mp (hs (hsub (mem_Ico.mpr
        (show i ≤ i + L i - 1 ∧ i + L i - 1 < i + L i by omega))))
      omega
    let b := min (j + L j) N
    have hdi := (mem_filter.mp hiD).2
    have hi_le : i ≤ j := hmin j dj
    have hb : b ≤ N := min_le_right _ _
    have he : i + L i ≤ b := le_min (by omega) hiN
    have inc : D ⊆ Ico i b := by
      intro k hk
      have hkl := (mem_filter.mp hk).2.1
      obtain ⟨hpos,hkS⟩ := fit k (ds hk)
      have hkn := mem_range.mp (hs (hkS (mem_Ico.mpr (show k ≤ k ∧ k < k + L k by omega))))
      exact mem_Ico.mpr ⟨hmin _ hk, lt_min hkl hkn⟩
    have hb' : (b : ℝ) - i ≤ 2 * L j := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show b ≤ 2 * L j + i by unfold b; omega)
    have gain : (∑ k ∈ D, J k) ≤ 2 * A * (L j : ℝ) := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg inc (fun k _ _ => hj k)) ?_
      exact (cap i hiM b he hb).trans ((mul_le_mul_of_nonneg_left hb' ha).trans_eq (by ring))
    have pay : c * (∑ k ∈ D, J k) ≤ 2 * A * ∑ r ∈ U, p r := by
      exact (mul_le_mul_of_nonneg_left gain hc.le).trans
        ((show c * (2 * A * (L j : ℝ)) = 2 * A * (c * L j) by ring).trans_le
          (mul_le_mul_of_nonneg_left (cost j hjm) (by positivity)))
    rw [←sum_sdiff ds, ←sum_sdiff (show U ⊆ S from sub), mul_add, mul_add]
    exact add_le_add rest pay

end SimilarityOverlap
