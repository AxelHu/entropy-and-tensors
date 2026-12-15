import TangentMedian.Rail

/-! A weighted median with a gap. The entire tie mass is kept together.
A common upper envelope accounts for a fractional split among the ties. -/
noncomputable section
namespace TangentMedian
open Finset

variable {ι : Type*} [Fintype ι] {a : ι → ℝ} {δ : ℝ}

structure Format (a : ι → ℝ) (δ : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  mass : ∑ i, a i = 1
  gap : 0 ≤ δ
  cut : ∀ I : Finset ι, (∑ i ∈ I, a i) ≤ 1/2 → (∑ i ∈ I, a i) ≤ 1/2-δ

lemma Format.pivot (A : Format a δ) (s : ι → ℝ) :
    ∃ j, (∑ i, if s i < s j then a i else 0) ≤ 1/2-δ ∧
      (∑ i, if s j < s i then a i else 0) ≤ 1/2-δ := by
  have hu : (univ : Finset ι).Nonempty := by
    by_contra! h
    have hh := A.mass
    rw [h,sum_empty] at hh
    norm_num at hh
  let F (t : ℝ) := ∑ i, if s i ≤ t then a i else 0
  let S := univ.filter fun i => 1/2 ≤ F (s i)
  have hn : S.Nonempty := by
    obtain ⟨i,hi,hmax⟩ := univ.exists_max_image s hu
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    dsimp [F]
    rw [sum_ite_of_true hmax, A.mass]
    norm_num
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image s hn
  have hj' : 1/2 ≤ F (s j) := (mem_filter.mp hj).2
  refine ⟨j,?_,?_⟩
  · rw [← sum_filter]
    apply A.cut
    let L := univ.filter fun i => s i < s j
    rcases L.eq_empty_or_nonempty with he | hne
    · dsimp [L] at he; rw [he,sum_empty]; norm_num
    obtain ⟨i,hi,hm⟩ := L.exists_max_image s hne
    have hlow : F (s i) < 1/2 := by
      by_contra! h
      exact (not_le.mpr (mem_filter.mp hi).2) (hmin i (mem_filter.mpr ⟨mem_univ i,h⟩))
    apply le_trans _ hlow.le
    dsimp [F]
    rw [sum_filter]
    apply sum_le_sum
    intro k hk
    by_cases hl : s k < s j
    · rw [if_pos hl,if_pos (hm k (mem_filter.mpr ⟨hk,hl⟩))]
    · rw [if_neg hl]; split <;> simp [A.nonneg]
  · rw [← sum_filter]
    apply A.cut
    rw [sum_filter]
    have he : (∑ i, if s j < s i then a i else 0)+F (s j) = 1 := by
      unfold F
      rw [← sum_add_distrib,← A.mass]
      refine sum_congr rfl (fun i _ => ?_)
      rcases le_or_gt (s i) (s j) with h | h
      · simp [h,not_lt.mpr h]
      · simp [h,not_le.mpr h]
    linarith

lemma Format.charge (A : Format a δ) {s r : ι → ℝ} {j : ι} {x y z : ℝ}
    (hL : (∑ i, if s i < s j then a i else 0) ≤ 1/2-δ)
    (hR : (∑ i, if s j < s i then a i else 0) ≤ 1/2-δ)
    (left : ∀ i, s i ≤ s j → r i ≤ x) (right : ∀ i, s j ≤ s i → r i ≤ y)
    (tie : ∀ i, s i = s j → r i ≤ z) :
    (∑ i, a i * r i) ≤ (1/2-δ)*(x+y)+2*δ*z := by
  let b := min x (min y z)
  have bx : b ≤ x := min_le_left ..
  have by' : b ≤ y := (min_le_right ..).trans (min_le_left ..)
  have bz : b ≤ z := (min_le_right ..).trans (min_le_right ..)
  calc
    _ ≤ (∑ i, a i)*b + (∑ i, if s i < s j then a i else 0)*(x-b) +
        (∑ i, if s j < s i then a i else 0)*(y-b) := by
      rw [sum_mul,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum (fun i _ => ?_)
      rcases lt_trichotomy (s i) (s j) with h | h | h
      · rw [if_pos h,if_neg (not_lt.mpr h.le)]
        nlinarith only [mul_le_mul_of_nonneg_left (left i h.le) (A.nonneg i)]
      · rw [if_neg (not_lt.mpr h.ge),if_neg (not_lt.mpr h.le)]
        have hi := le_min (left i h.le) (le_min (right i h.ge) (tie i h))
        simpa using mul_le_mul_of_nonneg_left hi (A.nonneg i)
      · rw [if_neg (not_lt.mpr h.le),if_pos h]
        nlinarith only [mul_le_mul_of_nonneg_left (right i h.le) (A.nonneg i)]
    _ ≤ _ := by
      rw [A.mass]
      nlinarith only [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr bx),
        mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr by'),mul_le_mul_of_nonneg_left bz A.gap]

end TangentMedian
