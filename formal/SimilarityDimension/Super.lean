import SimilarityDimension.Tubes
import SimilarityDimension.Down
import DiagonalDimension.Cons

/-! Exact law under blocking and its projection. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

def chain (x : W (W A m) n) : E := (List.ofFn x).foldr D.F 0
def dur (x : W (W A m) n) := ∑ i, D.ell (x i)

lemma chain_cons (a : W A m) (x : W (W A m) n) :
    D.chain (prepend a x) = D.F a (D.chain x) := by
  simp [chain,List.ofFn_succ,prepend]

lemma dur_cons (a : W A m) (x : W (W A m) n) :
    D.dur (prepend a x) = D.ell a + D.dur x := by
  simp [dur,Fin.sum_univ_succ,prepend]

lemma chain_cap (x : W (W A m) n) : ‖D.chain x‖ ≤ D.radius := by
  unfold chain
  generalize List.ofFn x = w
  induction w with
  | nil => simp
  | cons a w ih => exact D.Fcap a ih

lemma chain_law (m n : ℕ) (g : ℝ → E → ℝ) :
    mean (words (D.law m) n) (fun x => g (D.dur x) (D.chain x)) =
    mean (D.law (n*m)) (fun w => g (D.ell w) (D.B w)) := by
  induction n generalizing g with
  | zero =>
    rw [Nat.zero_mul]
    simp [chain,dur,ell,L,rat,B,trn]
  | succ n ih =>
    rw [mean_cons,Nat.succ_mul,Nat.add_comm (n*m) m,←maps_cat D.μ m (n*m)
      (fun w => g (D.ell w) (D.B w))]
    simp only [dur_cons,chain_cons,ell_cat,B_cat]
    refine Eq.trans ?_ (mean_indep (D.law m) (D.law (n*m)) (fun a w =>
      g (D.ell a + D.ell w) (D.F a (D.B w)))).symm
    exact mean_eq _ fun a _ => ih (fun r z => g (D.ell a+r) (D.F a z))

open Submodule
variable [FiniteDimensional ℝ E] (V : Submodule ℝ E) (h : D.Stable V)

lemma down_chain (x : W (W A m) n) : (D.down V h).chain x = out V (D.chain x) := by
  unfold chain
  generalize List.ofFn x = w
  induction w with
  | nil => simp
  | cons a w ih => rw [List.foldr_cons,List.foldr_cons,ih,D.down_F V h]


end SIFS

end SimilarityDimension
