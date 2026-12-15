import BilinearTails.ShadowPrice
import Mathlib.Tactic.Ring

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearMoments
variable [Fintype ι] [FiniteDimensional K V]
variable (U : ι → Submodule K (Dual K V)) (A : Submodule K (ι → Bi K V))

lemma coordinate_price (ha : ∀ B ∈ A, ∀ i, ZeroDiag (B i))
    (hr : ∀ B ∈ A, ∑ i, rk (B i) ≤ r) (i : ι) :
    finrank K ((A ⊓ LinearMap.ker (reduce U)).map (LinearMap.proj i)) ≤
        2 * finrank K (smaller U) * r := by
  let E := (A ⊓ LinearMap.ker (reduce U)).map (LinearMap.proj i)
  let T := supportAt U i
  have out (C : Bi K V) (h : C ∈ E) (x : V) : C x ∈ T := by
    obtain ⟨B,hB,rfl⟩ := h
    have hc : Submodule.Quotient.mk (pack B x) = (0 : (ι → Dual K V) ⧸ smaller U) :=
      DFunLike.congr_fun (show reduce U B = 0 from hB.2) x
    exact ⟨pack B x, (Submodule.Quotient.mk_eq_zero _).mp hc,rfl⟩
  have hin (C : Bi K V) (h : C ∈ E) : (LinearMap.ker C).dualAnnihilator ≤ T := by
    have hc : ZeroDiag C := by
      obtain ⟨B,hB,rfl⟩ := h
      exact ha B hB.1 i
    rw [← skew_image hc]
    rintro _ ⟨x,rfl⟩
    exact out C h x
  obtain ⟨C,hC,hE⟩ := rectangle E T T out hin
  have he : finrank K (LinearMap.range C) ≤ r := by
    obtain ⟨B,hB,rfl⟩ := hC
    have hh : rk (B i) ≤ ∑ j, rk (B j) := single_le_sum (f:=fun j => rk (B j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact hh.trans (hr B hB.1)
  have ht : finrank K T ≤ finrank K (smaller U) := Submodule.finrank_map_le _ _
  rw [← two_mul,mul_comm] at hE
  exact hE.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht) he)

omit [FiniteDimensional K V] in
lemma product_budget [FiniteDimensional K X] (P : Submodule K (ι → X))
    (E : ι → Submodule K X) (h : P ≤ family E)
    (hm : ∀ i, finrank K (E i) ≤ n) : finrank K P ≤ Fintype.card ι * n := by
  refine (Submodule.finrank_mono h).trans ?_
  rw [(fibEquiv E).finrank_eq,finrank_pi_fintype,← card_univ (α:=ι),
    ← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => hm i

lemma erased_price (ha : ∀ B ∈ A, ∀ i, ZeroDiag (B i))
    (hr : ∀ B ∈ A, ∑ i, rk (B i) ≤ r) :
    finrank K ↥(A ⊓ LinearMap.ker (reduce U)) ≤
      Fintype.card ι * (2 * finrank K (smaller U) * r) := by
  let E : ι → Submodule K (Bi K V) :=
    fun i => (A ⊓ LinearMap.ker (reduce U)).map (LinearMap.proj i)
  have h : A ⊓ LinearMap.ker (reduce U) ≤ family (X:=Bi K V) (K:=K) E := by
    intro B hB i
    exact ⟨B,hB,rfl⟩
  exact product_budget (K:=K) (X:=Bi K V) _ E h (coordinate_price U A ha hr)

/-- Exact finite version of the dual witness bound at the free
endpoint. The loss depends only on relations on proper subtuples,
not on the full dimension of the ambient space. -/
theorem near_free (hb : ∀ B ∈ A, ∀ x, pack B x ∈ relations U)
    (ha : ∀ B ∈ A, ∀ i, ZeroDiag (B i)) (hn : 3 ≤ Fintype.card ι)
    (hr : ∀ B ∈ A, ∑ i, rk (B i) ≤ r) :
    2 * Fintype.card ι * finrank K A ≤
       r * (finrank K (relations U) + 4 * Fintype.card ι ^ 2 * finrank K (smaller U)) := by
  rw [← FactorialThreshold.image_cost (K:=K) (V:=ι → Bi K V) (W:= V →ₗ[K] ((ι → Dual K V) ⧸ smaller U)) (reduce U) A,mul_add]
  have ht := Nat.add_le_add (shadow_price U A hb ha hn hr)
    (Nat.mul_le_mul_left (2 * Fintype.card ι) (erased_price U A ha hr))
  refine ht.trans_eq ?_
  ring

end BilinearTails
end
