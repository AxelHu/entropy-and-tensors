import SimilarityDimension.Panels
import SimilarityDimension.Expose

/-! Unscrambling conditional tests with an arbitrary weight on the total scalar. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Metric MeasureTheory Real Filter Topology
variable {b : ℕ} {f : Spin E → ℝ} {B L δ : ℝ}


def panelL (x : W (W A b) m) := (List.map D.L (List.ofFn x)).prod

lemma panelL_cons (x : W A b) (w : W (W A b) m) :
    D.panelL (prepend x w) = D.L x * D.panelL w := by
  simp [panelL,List.ofFn_succ,prepend]

lemma glass_weight (a : ℝ → ℝ) (f : Spin E → ℝ) (u : Spin E) :
    mean (D.law b) (fun x => a (D.L x) * D.glass x f u) =
      mean (D.law b) (fun x => a (D.L x) * D.pull x f u) := by
  simp only [glass,←mean_left]
  exact disintegrate_on _ D.L (fun x y => a (D.L x)*D.pull y f u) (fun x y he => by dsimp only;rw [he])

lemma panels_identity (a : ℝ → ℝ) (f : Spin E → ℝ) (u : Spin E) (b m : ℕ) :
    mean (words (D.law b) m) (fun w =>
      a (D.panelL w) * D.panels f (List.ofFn w) u) =
    mean (D.law (m*b)) (fun x => a (D.L x) * D.pull x f u) := by
  induction m generalizing a u with
  | zero =>
    rw [Nat.zero_mul]
    simp [List.ofFn_zero,panelL,panels,pull,L,O,rat,rot]
  | succ m ih =>
    rw [mean_cons,mean_mul,Nat.succ_mul,Nat.add_comm (m*b) b,D.mean_cat]
    have hw (w : W (W A b) m) :
        mean (D.law b) (fun x =>
          a (D.panelL (prepend x w)) * D.panels f (List.ofFn (prepend x w)) u) =
        mean (D.law b) (fun x =>
          a (D.L x * D.panelL w) * D.panels f (List.ofFn w) ((D.O x)⁻¹*u)) := by
      simp_rw [panelL_cons,show ∀ x, List.ofFn (prepend x w) = x::List.ofFn w from
        fun _ => by simp [List.ofFn_succ,prepend],panels]
      exact D.glass_weight (fun s => a (s*D.panelL w)) _ _
    simp_rw [hw]
    rw [mean_mul]
    refine mean_eq _ fun x _ => ?_
    rw [ih (fun s => a (D.L x * s)) ((D.O x)⁻¹*u)]
    simp [L_cat,pull,O_cat,mul_assoc]

lemma scalar_bound {R : ℝ} (a : ℝ → ℝ) (ha : ∀ t, |a t| ≤ 1)
    (f : Spin E → ℝ) (u : Spin E) (b m : ℕ)
    (h : mean (words (D.law b) m) (fun w => |D.panels f (List.ofFn w) u|) ≤ R) :
    |mean (D.law (m*b)) (fun x => a (D.L x) * D.pull x f u)| ≤ R := by
  rw [←panels_identity,abs_le]
  constructor
  · refine (neg_le_neg h).trans ?_
    rw [←mean_neg]
    refine mean_mono _ fun w => (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha _)
  refine le_trans (mean_mono _ fun w => (abs_le.mp ?_).2) h
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha _)

end SIFS

end SimilarityDimension
