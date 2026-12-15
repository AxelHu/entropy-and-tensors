import DiagonalDimension.Cons
import DiagonalDimension.ExactMask

/-! Control the diameter inside one exact key, coordinate by coordinate. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable {R : ℕ}

lemma codes_width (hr : D.Radius R) {T : Mask I n} (ht : Antitone T)
    (x y : W A n) (he : D.codes T x = D.codes T y) (i : I) :
    |D.B x i - D.B y i| ≤ 2*R*Real.exp (-D.lengthAt T x i) := by
  induction n with
  | zero =>
    have h : x = y := Subsingleton.elim _ _
    rw [h,sub_self,abs_zero]
    positivity
  | succ n ih =>
    by_cases hi : i ∈ T 0
    · have ha : D.atom (T 0) (x 0) = D.atom (T 0) (y 0) := congrFun he 0
      have hb := (keep_iff _).mp (congrArg Prod.snd ha) i hi
      have hm : D.r (x 0) = D.r (y 0) := congrArg Prod.fst ha
      have hh := ih (future_anti ht) (fun j => x j.succ) (fun j => y j.succ)
        (funext fun j => congrFun he j.succ)
      rw [B_cons,B_cons,Pi.add_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,←hm,←hb,
        add_sub_add_left_eq_sub,←mul_sub,abs_mul,lengthAt,Fin.sum_univ_succ]
      simp only [travel,if_pos hi,neg_add,neg_neg,Real.exp_add,Real.exp_log (D.rpos _ _)]
      exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (mul_left_comm _ _ _)
    · have hz : D.lengthAt T x i = 0 := sum_eq_zero fun j _ =>
        if_neg (fun h => hi (ht (Fin.zero_le j) h))
      rw [hz,neg_zero,Real.exp_zero,mul_one]
      refine (abs_sub _ _).trans ?_
      linarith only [Radius.cap D x hr i, Radius.cap D y hr i]

end DIFS

end DiagonalDimension
