import DiagonalDimension.PositiveLetters
import DiagonalDimension.NoOverlap

/-! No two same-length words agree as maps: this hypothesis passes to the positive support. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

variable (μ : Law A)

variable (r b : A → I → ℝ)

/-- First letter outermost, hence a right fold. -/
def affineWord (i : I) (w : W A n) (z : ℝ) : ℝ :=
  (List.ofFn w).foldr (fun a t => b a i + r a i * t) z

variable (hp : ∀ a i, 0 < |r a i|) (hc : ∀ a i, |r a i| < 1)

lemma eval_live (i : I) (w : W (Live μ) n) :
    (positiveSystem μ r b hp hc).scalar w i = affineWord r b i (fun j => (w j).val) := by
  let D := positiveSystem μ r b hp hc
  funext z
  rw [DIFS.scalar,DIFS.B,DIFS.L,affineWord,List.ofFn_comp' w Subtype.val,List.foldr_map]
  generalize List.ofFn w = u
  induction u with
  | nil => simp [DIFS.trn,DIFS.rat]
  | cons a l ih =>
    rw [DIFS.trn,DIFS.rat,List.foldr_cons,←ih,Pi.add_apply,Pi.mul_apply,Pi.mul_apply]
    change b a.val i + r a.val i * D.trn l i + r a.val i * D.rat l i * z =
      b a.val i + r a.val i * (D.trn l i + D.rat l i * z)
    ring

lemma free_live (ho : ∀ (n : ℕ) (i : I), Function.Injective (affineWord (n:=n) r b i)) :
    (positiveSystem μ r b hp hc).NoOverlap := by
  intro n i x y h
  have e : (positiveSystem μ r b hp hc).scalar x i =
      (positiveSystem μ r b hp hc).scalar y i := h
  rw [eval_live,eval_live] at e
  exact funext fun j => Subtype.ext (congrFun (ho n i e) j)

end DiagonalDimension
