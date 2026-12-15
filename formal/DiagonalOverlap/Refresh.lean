import DiagonalOverlap.Mean

/-! Swapping a fixed set of coordinates with fresh independent samples. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

def refresh (S : Finset I) (w z : I → A) : I → A :=
  fun i => if i ∈ S then z i else w i

def exchange (S : Finset I) : Equiv.Perm ((I → A) × (I → A)) :=
  Function.Involutive.toPerm
    (fun w => (refresh S w.1 w.2, refresh S w.2 w.1)) (by
      intro x
      apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [refresh, hi])

variable (μ : I → Law A) (S : Finset I)

lemma exchange_mass (x : (I → A) × (I → A)) :
    (indep (joint μ) (joint μ)).p (exchange S x) =
    (indep (joint μ) (joint μ)).p x := by
  change (∏ i, (μ i).p (refresh S x.1 x.2 i)) * (∏ i, (μ i).p (refresh S x.2 x.1 i)) =
    (∏ i, (μ i).p (x.1 i)) * (∏ i, (μ i).p (x.2 i))
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [refresh, hi, mul_comm]

/-- Average over a fresh block, leaving its following letters fixed. -/
def response (Z : (I → A) → ℝ) (w : I → A) : ℝ :=
  mean (joint μ) (fun z => Z (refresh S w z))

theorem refresh_factor (X Z : (I → A) → ℝ)
    (hX : ∀ w z, X (refresh S w z) = X w) :
    mean (joint μ) (fun w => X w * response μ S Z w) =
    mean (joint μ) (fun w => X w * Z w) := by
  let P := joint μ
  calc
    _ = mean (indep P P) (fun w => X w.1 * Z (refresh S w.1 w.2)) := by
      rw [mean_indep P P (fun w z => X w * Z (refresh S w z))]
      simp_rw [mean_left]
      rfl
    _ = mean (indep P P) (fun w => X w.1 * Z w.1) := by
      apply Fintype.sum_equiv (exchange S)
      intro x
      rw [exchange_mass]
      change _ = _ * (X (refresh S x.1 x.2) * Z (refresh S x.1 x.2))
      rw [hX]
    _ = _ := by
      rw [mean_indep P P (fun w _ => X w * Z w)]
      simp [P]

lemma mean_response (Z : (I → A) → ℝ) :
    mean (joint μ) (response μ S Z) = mean (joint μ) Z := by
  simpa only [one_mul] using refresh_factor μ S (fun _ => 1) Z (fun _ _ => rfl)

end DiagonalOverlap
