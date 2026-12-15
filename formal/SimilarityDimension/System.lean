import DiagonalDimension.Word
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Contractions by scalar multiples of arbitrary orthogonal maps. The first letter is outermost. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

/-- A finite similarity system with its positive letter law. -/
structure SIFS (A E : Type*) [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  μ : Law A
  pos : ∀ a, 0 < μ.p a
  r : A → ℝ
  U : A → E ≃ₗᵢ[ℝ] E
  b : A → E
  rpos : ∀ a, 0 < r a
  rlt : ∀ a, r a < 1

namespace SIFS
variable (D : SIFS A E)

def letter (a : A) (x : E) := D.b a + D.r a • D.U a x
abbrev law (n : ℕ) := words D.μ n

def rat : List A → ℝ
  | [] => 1
  | a :: w => D.r a * rat w

def rot : List A → E ≃ₗᵢ[ℝ] E
  | [] => 1
  | a :: w => D.U a * rot w

def trn : List A → E
  | [] => 0
  | a :: w => D.letter a (trn w)

def L (x : W A n) := D.rat (List.ofFn x)
def O (x : W A n) := D.rot (List.ofFn x)
def B (x : W A n) := D.trn (List.ofFn x)
def F (x : W A n) (z : E) := D.B x + D.L x • D.O x z
def P (x : W A n) := (D.L x)⁻¹ • D.B x

lemma rat_append (x y : List A) : D.rat (x++y) = D.rat x * D.rat y := by
  induction x with
  | nil => simp [rat]
  | cons a x ih => simp [rat,ih,mul_assoc]

lemma rot_append (x y : List A) : D.rot (x++y) = D.rot x * D.rot y := by
  induction x with
  | nil => simp [rot]
  | cons a x ih => simp [rot,ih,mul_assoc]

lemma mul_apply (U V : E ≃ₗᵢ[ℝ] E) (z : E) : (U*V) z = U (V z) := rfl
lemma one_apply (z : E) : (1 : E ≃ₗᵢ[ℝ] E) z = z := rfl

lemma trn_append (x y : List A) :
    D.trn (x++y) = D.trn x + D.rat x • D.rot x (D.trn y) := by
  induction x with
  | nil => simp [trn,rat,rot,one_apply]
  | cons a x ih => simp [trn,letter,rat,rot,ih,mul_apply,map_add,map_smul,smul_add,mul_smul,add_assoc]

lemma L_cat (w : W A m × W A n) : D.L (cat w) = D.L w.1 * D.L w.2 := by
  simp only [L,cat,List.ofFn_fin_append,rat_append]

lemma O_cat (w : W A m × W A n) : D.O (cat w) = D.O w.1 * D.O w.2 := by
  simp only [O,cat,List.ofFn_fin_append,rot_append]

lemma B_cat (w : W A m × W A n) :
    D.B (cat w) = D.B w.1 + D.L w.1 • D.O w.1 (D.B w.2) := by
  simp only [B,L,O,cat,List.ofFn_fin_append,trn_append]

lemma F_cat (w : W A m × W A n) (z : E) : D.F (cat w) z = D.F w.1 (D.F w.2 z) := by
  simp [F,B_cat,L_cat,O_cat,mul_apply,map_add,map_smul,smul_add,mul_smul,add_assoc]

lemma act (w : List A) (z : E) :
    w.foldr D.letter z = D.trn w + D.rat w • D.rot w z := by
  induction w with
  | nil => simp [trn,rat,rot,one_apply]
  | cons a x ih => simp [trn,letter,rat,rot,ih,mul_apply,map_add,map_smul,smul_add,mul_smul,add_assoc]

lemma L_prod (x : W A n) : D.L x = ∏ j, D.r (x j) := by
  induction n with
  | zero => simp [L,rat]
  | succ n ih =>
    rw [Fin.prod_univ_succ,←ih (fun j => x j.succ)]
    simp only [L,List.ofFn_succ,rat]

lemma Lpos (x : W A n) : 0 < D.L x := by
  rw [L_prod]
  exact prod_pos fun j _ => D.rpos (x j)

lemma Lne (x : W A n) : D.L x ≠ 0 := (D.Lpos x).ne'

lemma Lone (x : W A n) : D.L x ≤ 1 := by
  rw [L_prod]
  exact prod_le_one (fun j _ => (D.rpos (x j)).le) (fun j _ => (D.rlt (x j)).le)

lemma F_dist (w : W A n) (x y : E) :
    ‖D.F w x - D.F w y‖ = D.L w * ‖x-y‖ := by
  rw [F,F,add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (D.Lpos _),LinearIsometryEquiv.norm_map]

lemma F_zero (w : W A n) : D.F w 0 = D.B w := by simp [F]

end SIFS

end SimilarityDimension
