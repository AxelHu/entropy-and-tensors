import SimilarityDimension.QuotientSpace

/-! The quotient system; exact commutation with projection holds on every finite word. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)

omit [FiniteDimensional ℝ E] in
lemma one_turn (h : D.Stable V) (a : A) : turn V (D.U a) = V := by
  simpa [O,rot] using h 1 (fun _ => a)

def down (h : D.Stable V) : SIFS A Vᗮ where
  μ := D.μ
  pos := D.pos
  r := D.r
  U a := rotate V (D.U a) (D.one_turn V h a)
  b a := out V (D.b a)
  rpos := D.rpos
  rlt := D.rlt

lemma down_letter (a : A) (x : E) :
    (D.down V h).letter a (out V x) = out V (D.letter a x) := by
  simp only [letter,down,rotate_out,map_add,map_smul]

lemma down_L (x : W A n) : (D.down V h).L x = D.L x := by rw [L_prod,L_prod];rfl

lemma down_O (x : W A n) (z : E) :
    (D.down V h).O x (out V z) = out V (D.O x z) := by
  rw [O,O]
  generalize List.ofFn x = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [rot,rot,mul_apply,ih,mul_apply]
    exact rotate_out _ _ _ _

lemma down_B (x : W A n) : (D.down V h).B x = out V (D.B x) := by
  rw [B,B]
  generalize List.ofFn x = l
  induction l with
  | nil => simp [trn]
  | cons a l ih => rw [trn,trn,ih,D.down_letter]

lemma down_P (x : W A n) : (D.down V h).P x = out V (D.P x) := by
  rw [P,P,D.down_L,D.down_B,map_smul]

lemma down_F (x : W A n) (z : E) :
    (D.down V h).F x (out V z) = out V (D.F x z) := by
  rw [F,F,D.down_L,D.down_B,D.down_O,map_add,map_smul]

lemma down_chi : (D.down V h).chi = D.chi := rfl


end SIFS

end SimilarityDimension
