import SimilarityDimension.JumpCover
import SimilarityDimension.JumpEnds

/-! Moving just one old block: normalized displacement is amplified by exactly the inverse suffix contraction. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {N M b ℓ : ℕ}

variable {c C δ ε s : ℝ} {B : List A → Prop}

def impact (x y : W A n) (z : E) :=
  ‖(D.P x - D.P y) + (D.O x z - D.O y z)‖

lemma impact_sym (x y : W A n) (z : E) : D.impact x y z = D.impact y x z := by
  rw [impact,impact,←norm_neg]
  exact congrArg norm (by abel)

lemma p_cat (x : W A m) (y : W A n) :
    (D.law (m+n)).p (cat (x,y)) = (D.law m).p x * (D.law n).p y := by
  change (∏ i, D.μ.p (Fin.append x y i)) = (∏ i, D.μ.p (x i)) * ∏ i, D.μ.p (y i)
  rw [Fin.prod_univ_add]
  simp

lemma pay_tail (x y : W A n) (z : W A k) (t : ℝ) :
    exp t * ‖D.P (cat (x,z)) - D.P (cat (y,z))‖ =
      exp (t+D.ell z) * D.impact x y (D.B z) := by
  rw [D.position_end,D.position_end,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (D.Lpos _)),exp_add,D.exp_ell,mul_assoc,impact]
  congr 3
  abel

def outer (b : ℕ) (C : ℝ) := exp (((b:ℝ)+1)*D.high)*C

lemma impact_jump {v v' : W A n} (u : W A b) (w : W A k)
    (ht : 0 < s-t) (hw : D.Crossing (s-t) (List.ofFn w))
    (hh : D.L v = D.L v') (hc : c ≤ exp s * D.impact v v' (D.F u (D.B w)))
    (hC : exp s * D.impact v v' (D.F u (D.B w)) ≤ C)
    (ho : ∀ z, ‖z‖ ≤ D.radius → exp s * ‖D.O v z-D.O v' z‖ ≤ C)
    (hδ : exp (t-s) * C ≤ δ) :
    (D.pose (cat (v,cat (u,w)))).Jump (D.pose (cat (v',cat (u,w))))
      D.radius t c (D.outer b C) δ := by
  have hl : s-t ≤ D.ell w := hw.1
  have hu : D.ell w < s-t+D.high := D.cross_upper ht hw
  simp only [Pose.Jump,pose,L_cat,hh,true_and,O_cat,mul_apply]
  rw [D.pay_tail,ell_cat,B_cat]
  constructor
  · exact hc.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by linarith [D.ell_nn u])) (norm_nonneg _))
  constructor
  · have he : t+(D.ell u+D.ell w) ≤ ((b:ℝ)+1)*D.high+s := by
      linarith [D.le_high u]
    unfold outer
    refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (norm_nonneg _)).trans ?_
    rw [exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left hC (exp_pos _).le
  intro z hz
  have he := mul_le_mul_of_nonneg_left (ho (D.O u (D.O w z)) (by simpa using hz))
    (exp_pos (t-s)).le
  rw [←mul_assoc,←exp_add,sub_add_cancel] at he
  exact he.trans hδ

end SIFS

end SimilarityDimension
