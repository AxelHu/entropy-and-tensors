import SimilarityDimension.Wallet
import DiagonalDimension.Refinement

/-! A shifted cut carries an inverse square-root surcharge. This also excludes accidental cuts at exponentially smaller scales. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real MeasureTheory

variable {Ω K I : Type*} [Fintype Ω] [Fintype I]

def cutHit (x y t : ℝ) := mark (decide (x ≤ t) ≠ decide (y ≤ t))

lemma cutHit_sym (x y : ℝ) : cutHit x y = cutHit y x := by
  funext t
  unfold cutHit
  rw [ne_comm]

lemma cutHit_paid (x y : ℝ) : Paid (cutHit x y) |x-y| := by
  wlog h : x ≤ y
  · rw [cutHit_sym,abs_sub_comm]
    exact this y x (le_of_not_ge h)
  have he : cutHit x y = (Set.Ico x y).indicator 1 := by
    funext t
    simp only [Set.indicator,Set.mem_Ico,cutHit,mark,Pi.one_apply,ne_eq,decide_eq_decide]
    split_ifs <;> first | rfl | exfalso; simp_all; grind
  refine ⟨fun t => mark_nn _,?_⟩
  rw [he,integrable_indicator_iff measurableSet_Ico,
      integral_indicator_one measurableSet_Ico,volume_real_Ico,max_eq_left (sub_nonneg.mpr h),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  exact ⟨integrableOn_const (by simp), le_rfl⟩

def premium (d : ℝ) := 1 + (√d)⁻¹

lemma premium_ge (d : ℝ) : 1 ≤ premium d :=
  le_add_of_nonneg_right (by positivity)

lemma premium_pay {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    premium d * (4*d) ≤ 8 * √d := by
  rcases hd.eq_or_lt with h|h
  · simp [←h]
  have h' := sqrt_pos_of_pos h
  have hs : √d ≤ 1 := (sqrt_le_iff.mpr ⟨by norm_num,by simpa using hu⟩)
  rw [premium,add_mul,one_mul,←mul_assoc, mul_comm (√d)⁻¹, mul_assoc,
    inv_mul_eq_div,div_eq_iff h'.ne' |>.mpr (show d = √d*√d from (mul_self_sqrt hd).symm)]
  nlinarith [sq_sqrt hd]

def separationFee (X : Ω → I → ℝ) (k : Ω → K) (x y : Ω)
    (l : I × Fin (2*4+1)) (a : ℝ) :=
  premium |X x l.1-X y l.1| * cutHit (tests X k 4 l x) (tests X k 4 l y) a

omit [Fintype Ω] [Fintype I] in
lemma separation_paid (X : Ω → I → ℝ) (k : Ω → K) (h : Fits X k)
    (x y : Ω) (he : k x = k y) (l : I × Fin (2*4+1)) :
    Paid (separationFee X k x y l) (8 * √|X x l.1-X y l.1|) := by
  refine ((cutHit_paid (tests X k 4 l x) (tests X k 4 l y)).scale
    (zero_le_one.trans (premium_ge |X x l.1-X y l.1|))).relax ?_
  simp only [tests,tile,(representative_eq k x y).mpr he,sub_sub_sub_cancel_right,←mul_sub,
    add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) 4)]
  norm_num
  exact premium_pay (abs_nonneg _) (h x y he _)

end SimilarityDimension
