import Anticipation.Signal
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-! At most two boundary blocks can affect a window. Only their marked slots cost extra digits. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

def marks (e : ℕ) := (range (width e)).image (slot e)

theorem mem_marks {e i : ℕ} : i ∈ marks e ↔ marked e i := by
  simp [marks,marked]

theorem nmarks (e : ℕ) : (marks e).card = width e := by
  rw [marks, card_image_of_injective _ (fun _ _ h => slot_unique h),card_range]

theorem mark_block {e i : ℕ} (h : i ∈ marks e) : block e i := by
  obtain ⟨j,hj,rfl⟩ := mem_marks.mp h
  exact slot_mem hj

theorem small_marks (e a b : ℕ) :
    ((Ico a b) ∩ marks e).card ≤ Nat.sqrt (b-a)+1 := by
  let s := (range (width e)).filter (fun j => slot e j ∈ Ico a b)
  have heq : (Ico a b) ∩ marks e = s.image (slot e) := by
    ext i
    constructor
    · intro h
      obtain ⟨hi,hi'⟩ := mem_inter.mp h
      obtain ⟨j,hj,rfl⟩ := mem_marks.mp hi'
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hi⟩,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hm,hi⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨hi,mem_marks.mpr ⟨j,mem_range.mp hm,rfl⟩⟩
  rw [heq]
  apply le_trans card_image_le
  rcases s.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  let p := s.min' hs
  let q := s.max' hs
  have u : p ≤ q := s.min'_le q (s.max'_mem hs)
  have v : s.card ≤ q-p+1 := by
    have incl : s ⊆ Icc p q :=
      fun i hi => mem_Icc.mpr ⟨s.min'_le i hi,s.le_max' i hi⟩
    have t := card_le_card incl
    rw [Nat.card_Icc] at t
    omega
  have fp := mem_Ico.mp (mem_filter.mp (show p ∈ s from s.min'_mem hs)).2
  obtain ⟨w,fq⟩ := mem_filter.mp (show q ∈ s from s.max'_mem hs)
  have hh := mem_range.mp w
  have hq := mem_Ico.mp fq
  have hstep : (q-p)*width e ≤ b-a := by
    rw [Nat.sub_mul]
    unfold slot at fp hq
    omega
  have ht : q-p ≤ Nat.sqrt (b-a) :=
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ (by omega : q-p ≤ width e)).trans hstep)
  omega

def fringe (a b e : ℕ) := e = atBlock a ∨ e = atBlock b

noncomputable def exceptions (a b : ℕ) := Ico a b ∩ (marks (atBlock a) ∪ marks (atBlock b))

theorem outcard (a b : ℕ) : (exceptions a b).card ≤ 2 * Nat.sqrt (b-a)+2 := by
  rw [exceptions,inter_union_distrib_left]
  apply le_trans (card_union_le _ _)
  have h := small_marks (atBlock a) a b
  have g := small_marks (atBlock b) a b
  omega

theorem exceptional {a b e i : ℕ} (hf : fringe a b e) (hi : i ∈ Ico a b)
    (hm : marked e i) : i ∈ exceptions a b := by
  refine mem_inter.mpr ⟨hi, mem_union.mpr ?_⟩
  rcases hf with rfl|rfl
  · exact Or.inl (mem_marks.mpr hm)
  · exact Or.inr (mem_marks.mpr hm)

theorem internal {a b e i : ℕ} (hf : ¬fringe a b e) (h : block e i)
    (hi : i ∈ Ico a b) : start e ≥ a ∧ start (e+1) ≤ b := by
  obtain ⟨hm,hn⟩ := mem_Ico.mp hi
  constructor
  · by_contra hu
    exact hf (.inl (atBlock_eq (e := e) (i := a)
      ⟨by omega, hm.trans_lt h.2⟩).symm)
  · by_contra hu
    exact hf (.inr (atBlock_eq (e := e) (i := b)
      ⟨h.1.trans hn.le, by omega⟩).symm)

theorem inside {a b e i : ℕ} (hf : ¬fringe a b e) (h : block e i) (hi : i ∈ Ico a b)
    (j : ℕ) (hj : block e j) : j ∈ Ico a b := by
  obtain ⟨u,v⟩ := internal hf h hi
  exact mem_Ico.mpr ⟨u.trans hj.1,hj.2.trans_le v⟩

end Anticipation
