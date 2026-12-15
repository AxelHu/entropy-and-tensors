import ExactTuza.Rates
import ExactTuza.Gap

/-! An indicator bound for one defect. No conditioning on a null set or independence approximation is used. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

lemma event_bound (s : Sys ι V a b) (i : ι) (x : V) (hx : x ∈ s.B i)
    (R : Finset V) :
    bit (insert x (s.Q i) ⊆ R) ≤ bit (s.exposed i x R) +
      (∑ y ∈ (s.B i).erase x, bit (insert y (insert x (s.Q i)) ⊆ R)) +
      (∑ j ∈ s.rivals (insert x (s.Q i)), bit (insert x (s.Q i) ∪ s.Q j ⊆ R)) := by
  let T := insert x (s.Q i)
  have hf : 0 ≤ ∑ y ∈ (s.B i).erase x, bit (insert y T ⊆ R) :=
    sum_nonneg fun _ _ => bit_nonneg _
  have hg : 0 ≤ ∑ j ∈ s.rivals T, bit (T ∪ s.Q j ⊆ R) :=
    sum_nonneg fun _ _ => bit_nonneg _
  have hh := bit_nonneg (s.exposed i x R)
  by_cases ht : T ⊆ R
  · rw [bit_pos ht]
    by_cases he : s.B i ∩ R = {x}
    · by_cases h : ∀ j ∈ s.I, s.Q j ⊆ R → s.Q j ⊆ T
      · have h' : s.exposed i x R := ⟨ht,he,h⟩
        rw [bit_pos h']
        exact (le_add_of_nonneg_right hf).trans (le_add_of_nonneg_right hg)
      push Not at h
      obtain ⟨j,hj,hj',hj''⟩ := h
      have hu : 1 ≤ ∑ j ∈ s.rivals T, bit (T ∪ s.Q j ⊆ R) :=
        bit_hit (A:=fun j => T ∪ s.Q j ⊆ R) (mem_filter.mpr ⟨hj,hj''⟩)
          (union_subset ht hj')
      exact hu.trans (le_add_of_nonneg_left (add_nonneg hh hf))
    have hs : ¬s.B i ∩ R ⊆ {x} := fun he' => he (Subset.antisymm he'
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,ht (mem_insert_self _ _)⟩)))
    obtain ⟨y,hy,hn⟩ := not_subset.mp hs
    have hu : 1 ≤ ∑ y ∈ (s.B i).erase x, bit (insert y T ⊆ R) :=
      bit_hit (A:=fun y => insert y T ⊆ R) (mem_erase.mpr
        ⟨fun he => hn (mem_singleton.mpr he),(mem_inter.mp hy).1⟩)
        (insert_subset (mem_inter.mp hy).2 ht)
    exact (hu.trans (le_add_of_nonneg_left hh)).trans (le_add_of_nonneg_right hg)
  rw [bit_neg ht]
  exact add_nonneg (add_nonneg hh hf) hg

lemma event_average (hi : i ∈ s.I) (hx : x ∈ s.B i) (p : ℝ)
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p^(b+1) ≤ avg p s.space (fun R => bit (s.exposed i x R)) +
      (∑ y ∈ (s.B i).erase x, p^#(insert y (insert x (s.Q i)))) +
      (∑ j ∈ s.rivals (insert x (s.Q i)), p^#(insert x (s.Q i) ∪ s.Q j)) := by
  let T := insert x (s.Q i)
  have ht : T ⊆ s.space := insert_subset (inside hi (mem_union_left _ hx))
    (subset_union_right.trans (inside hi))
  have hn : #T=b+1 := by rw [show T=insert x (s.Q i) from rfl,
    card_insert_of_notMem (miss hi hx),s.width _ hi]
  have hu (y) (hy : y ∈ (s.B i).erase x) : insert y T ⊆ s.space :=
    insert_subset (inside hi (mem_union_left _ (mem_of_mem_erase hy))) ht
  have hv (j) (hj : j ∈ s.rivals T) : T ∪ s.Q j ⊆ s.space :=
    union_subset ht (subset_union_right.trans (inside (mem_filter.mp hj).1))
  have h := avg_le (X:=s.space) hp (s.event_bound i x hx)
  rw [avg_bit ht,hn,avg_add,avg_add,avg_hits (fun y => insert y T) _ hu,
    avg_hits (fun j => T ∪ s.Q j) _ hv] at h
  exact h

end Sys

end ExactTuza
