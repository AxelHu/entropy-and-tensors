import DiagonalDimension.Word

/-! Signed diagonal systems and exact concatenation. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

/-- Diagonal affine contractions on a finite alphabet. Equal linear parts
in a given coordinate are allowed, as are negative entries. -/
structure DIFS (A I : Type*) [Fintype A] where
  μ : Law A
  pos : ∀ a, 0 < μ.p a
  r : A → I → ℝ
  b : A → I → ℝ
  rpos : ∀ a i, 0 < |r a i|
  rlt : ∀ a i, |r a i| < 1

namespace DIFS
variable (D : DIFS A I)

abbrev law (n : ℕ) := words D.μ n

def rat : List A → I → ℝ
  | [] => 1
  | a :: w => D.r a * rat w

def trn : List A → I → ℝ
  | [] => 0
  | a :: w => D.b a + D.r a * trn w

def L (x : W A n) := D.rat (List.ofFn x)

def B (x : W A n) := D.trn (List.ofFn x)

lemma rat_append (x y : List A) : D.rat (x++y) = D.rat x * D.rat y := by
  induction x with
  | nil => simp [rat]
  | cons a x ih => simp [rat,ih,mul_assoc]

lemma trn_append (x y : List A) : D.trn (x++y) = D.trn x + D.rat x * D.trn y := by
  induction x with
  | nil => simp [trn,rat]
  | cons a x ih => simp [trn,rat,ih,mul_add,mul_assoc,add_assoc]

lemma L_cat (w : W A m × W A n) : D.L (cat w) = D.L w.1 * D.L w.2 := by
  simp only [L,cat,List.ofFn_fin_append,rat_append]

lemma B_cat (w : W A m × W A n) : D.B (cat w) = D.B w.1 + D.L w.1 * D.B w.2 := by
  simp only [B,L,cat,List.ofFn_fin_append,trn_append]

lemma L_prod (x : W A n) (i : I) : D.L x i = ∏ j, D.r (x j) i := by
  induction n with
  | zero => simp [L,rat]
  | succ n ih =>
    rw [Fin.prod_univ_succ,←ih (fun j => x j.succ)]
    simp only [L,List.ofFn_succ,rat,Pi.mul_apply]

lemma Lpos (x : W A n) (i : I) : 0 < |D.L x i| := by
  rw [L_prod,abs_prod]
  exact prod_pos fun j _ => D.rpos (x j) i

lemma Lne (x : W A n) (i : I) : D.L x i ≠ 0 :=
  abs_pos.mp (D.Lpos x i)

lemma Lone (x : W A n) (i : I) : |D.L x i| ≤ 1 := by
  rw [L_prod,abs_prod]
  exact prod_le_one (fun j _ => (D.rpos (x j) i).le) (fun j _ => (D.rlt (x j) i).le)

end DIFS

end DiagonalDimension
