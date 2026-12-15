import DiagonalDimension.System

/-! Exact linear products have at most logarithmic entropy. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

def counts (x : W A n) (a : A) : Fin (n+1) :=
  ⟨(univ.filter fun i => x i = a).card, Nat.lt_succ_of_le (by
    simpa using card_filter_le (univ : Finset (Fin n)) (fun i => x i = a))⟩

omit [Fintype A] in
lemma count_card (x : W A n) (a : A) :
    (counts x a).val = (univ.filter fun i => x i = a).card := rfl

lemma prod_counts (x : W A n) (r : A → ℝ) :
    (∏ i, r (x i)) = ∏ a, r a ^ (counts x a).val := by
  rw [←prod_fiberwise univ x]
  refine prod_congr rfl fun a _ => ?_
  rw [count_card,←prod_const]
  exact prod_congr rfl fun i hi => congrArg r (mem_filter.mp hi).2

namespace DIFS
variable (D : DIFS A I)

lemma L_counts (x : W A n) (i : I) :
    D.L x i = ∏ a, (D.r a i) ^ (counts x a).val := by
  rw [L_prod]
  exact prod_counts x (fun a => D.r a i)

lemma L_read (x y : W A n) (h : counts x = counts y) : D.L x = D.L y := by
  funext i
  rw [L_counts,L_counts,h]

lemma type_cost (n : ℕ) (q : Law (W A n)) :
    q.H D.L ≤ (Fintype.card A:ℝ) * Real.log (n+1) := by
  refine (q.H_code D.L counts D.L_read).trans_eq ?_
  simp [Real.log_pow]

end DIFS

end DiagonalDimension
