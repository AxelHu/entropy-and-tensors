import DiagonalDimension.Diagonal

/-! Prefix costs and the partial coordinate in the conventional Lyapunov formula. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] [LinearOrder I]

def payment (S : Finset I) := ∑ j ∈ S, D.chi j

def overshoot := univ.filter fun i => D.h < D.payment (through i)

def share (i : I) :=
  (min D.h (D.payment (through i)) - min D.h (D.payment (earlier i))) / D.chi i

omit [Fintype I] [LinearOrder I] in
lemma payment_mono : Monotone D.payment :=
  fun _ _ he => sum_le_sum_of_subset_of_nonneg he (fun i _ _ => (D.chi_pos i).le)

lemma one_more (i : I) :
    D.payment (through i) = D.chi i + D.payment (earlier i) := by
  have hu : through i = insert i (earlier i) := by ext; simp [through,earlier,le_iff_eq_or_lt]
  rw [hu,payment,payment,sum_insert (by simp [earlier])]

lemma fitted (i : I) (h : D.payment (through i) ≤ D.h) : D.share i = 1 := by
  have h₁ := D.one_more i
  have h₂ := D.chi_pos i
  have h₃ : D.payment (earlier i) ≤ D.h := by linarith
  rw [share,min_eq_right h,min_eq_right h₃,h₁,add_sub_cancel_right,div_self h₂.ne']

lemma not_fitted (i : I) (h : D.h ≤ D.payment (earlier i)) : D.share i = 0 := by
  have h₁ : D.h ≤ D.payment (through i) := by linarith [D.one_more i,D.chi_pos i]
  rw [share,min_eq_left h₁,min_eq_left h,sub_self,zero_div]

lemma step_mono {i j : I} (h : i < j) :
    D.payment (through i) ≤ D.payment (earlier j) := by
  apply D.payment_mono
  intro k hk
  simp only [through,earlier,mem_filter,mem_univ,true_and] at hk ⊢
  exact lt_of_le_of_lt hk h

variable {D} {i : I} (hi : IsLeast (↑D.overshoot : Set I) i)
include hi

lemma first_high : D.h < D.payment (through i) := (mem_filter.mp hi.1).2

lemma preceding (j : I) (hj : j < i) : D.payment (through j) ≤ D.h :=
  le_of_not_gt (fun h => hj.not_ge (hi.2 (mem_filter.mpr ⟨mem_univ _,h⟩)))

lemma before_high : D.payment (earlier i) ≤ D.h := by
  rcases (earlier i).eq_empty_or_nonempty with he|he
  · simpa only [he,payment,sum_empty] using (show (0:ℝ) ≤ D.h from H_ge _ _)
  let j := (earlier i).max' he
  have hh : j < i := (mem_filter.mp (max'_mem _ he)).2
  refine le_trans (D.payment_mono ?_) (preceding hi j hh)
  exact fun k hk => mem_filter.mpr ⟨mem_univ _,le_max' _ _ hk⟩

lemma partial_budget :
    D.share i = (D.h - D.payment (earlier i)) / D.chi i ∧ 0 ≤ D.share i ∧ D.share i < 1 := by
  have hh := before_high hi
  have he := first_high hi
  rw [share,min_eq_left he.le,min_eq_right hh]
  refine ⟨rfl,div_nonneg (sub_nonneg.mpr hh) (D.chi_pos i).le,?_⟩
  rw [div_lt_one (D.chi_pos i)]
  linarith [D.one_more i]

end DIFS

end DiagonalDimension
