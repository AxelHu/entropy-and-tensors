import PadicOverlap.Mixture

/-! A common subset-sum description compresses an arbitrarily large collection of samples. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {Ω ι τ Y : Type*} [Fintype Ω] [Fintype ι] [Fintype τ] [AddCommMonoid Y]

/-- For each list entry it suffices to record how many inputs use it. -/
theorem dictionary (ν : Law Ω) (f : Ω → ι → Y) (v : τ → Y) (u : Ω → ι → Finset τ)
    (decode : ∀ x i, f x i = ∑ k ∈ u x i, v k) :
    ν.H (fun x => ∑ i, f x i) ≤
      (Fintype.card τ : ℝ) * Real.log (Fintype.card ι + 1) := by
  let S (x : Ω) (k : τ) := univ.filter fun i => k ∈ u x i
  let tag (x : Ω) (k : τ) : Fin (Fintype.card ι + 1) :=
    ⟨(S x k).card, Nat.lt_succ_of_le (card_le_univ _)⟩
  have h (x : Ω) : ∑ i, f x i = ∑ k, (tag x k).val • v k := by
    simp_rw [decode]
    calc
      _ = ∑ i, ∑ k, if k ∈ u x i then v k else 0 := by simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, sum_const]
  have hc := ν.H_code (fun x => ∑ i, f x i) tag (by
    intro x y he
    dsimp only
    rw [h, h, he])
  simpa [Fintype.card_fun, Real.log_pow] using hc

end Law

end PadicOverlap
