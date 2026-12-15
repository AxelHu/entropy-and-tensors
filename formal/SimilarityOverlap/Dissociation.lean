import SimilarityOverlap.Tree

/-! Lacunary lists have distinct subset sums even when the scale indices are arbitrarily large. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Scales
variable {v : ℤ → ℝ} {S : Finset ℤ}

structure Lacunary (v : ℤ → ℝ) (S : Finset ℤ) : Prop where
  pos : ∀ i ∈ S, 0 < v i
  gap : ∀ i ∈ S, ∀ j ∈ S, i < j → 2 * v j ≤ v i

namespace Lacunary

variable (h : Lacunary v S)
include h

lemma tail {s : Finset ℤ} (hs : s ⊆ S) {m : ℤ} (hm : m ∈ S)
    (hmt : ∀ j ∈ s, m < j) : ∑ i ∈ s, v i < v m := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with e | he
    · rw [e,sum_empty]; exact h.pos _ hm
    let i := s.min' he
    have hi : i ∈ s := s.min'_mem he
    have ht := ih (s.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hs)
      (hs hi) (fun _ hj => s.min'_lt_of_mem_erase_min' he hj)
    rw [←sum_erase_add _ _ hi]
    linarith [h.gap m hm i (hs hi) (hmt i hi)]

lemma different {s t : Finset ℤ} (hs : s ⊆ S) (ht : t ⊆ S)
    (hd : Disjoint s t) (he : (s ∪ t).Nonempty) : ∑ i ∈ s, v i ≠ ∑ i ∈ t, v i := by
  let m := (s ∪ t).min' he
  have hm : m ∈ s ∪ t := (s ∪ t).min'_mem he
  have ha : m ∈ S := union_subset hs ht hm
  rcases mem_union.mp hm with hms | hmt
  · have hu := h.tail ht ha (fun j hj =>
      lt_of_le_of_ne ((s ∪ t).min'_le j (mem_union_right _ hj))
        (fun e => disjoint_left.mp hd (e ▸ hms) hj))
    have hv := single_le_sum (f := v) (fun i hi => (h.pos _ (hs hi)).le) hms
    exact (hu.trans_le hv).ne'
  · have hu := h.tail hs ha (fun j hj =>
      lt_of_le_of_ne ((s ∪ t).min'_le j (mem_union_left _ hj))
        (fun e => disjoint_left.mp hd hj (e ▸ hmt)))
    have hv := single_le_sum (f := v) (fun i hi => (h.pos _ (ht hi)).le) hmt
    exact (hu.trans_le hv).ne

lemma inj : Set.InjOn (fun s : Finset ℤ => ∑ i ∈ s, v i) ↑S.powerset := by
  intro s hs t ht e
  by_contra hn
  have hdis : Disjoint (s \ t) (t \ s) := disjoint_left.mpr
    (fun _ h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1)
  have hne : (s \ t ∪ t \ s).Nonempty := by
    by_contra! hh
    rw [union_eq_empty,sdiff_eq_empty_iff_subset,sdiff_eq_empty_iff_subset] at hh
    exact hn (Subset.antisymm hh.1 hh.2)
  refine h.different (sdiff_subset.trans (mem_powerset.mp hs))
    (sdiff_subset.trans (mem_powerset.mp ht)) hdis hne ?_
  have h1 := sum_sdiff (f := v) (inter_subset_left (s₁ := s) (s₂ := t))
  have h2 := sum_sdiff (f := v) (inter_subset_right (s₁ := s) (s₂ := t))
  have e1 : s \ (s ∩ t) = s \ t := by ext; simp
  have e2 : t \ (s ∩ t) = t \ s := by ext; simp
  rw [e1] at h1
  rw [e2] at h2
  change ∑ i ∈ s, v i = ∑ i ∈ t, v i at e
  linarith

end Lacunary

end Scales

end SimilarityOverlap
