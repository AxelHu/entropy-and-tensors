import DiagonalDimension.PairCondition

/-! A finite two-level entropy decomposition by explicit prefix and suffix. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

lemma CE_exchange (μ : Law Ω) (k : Ω → K) (f : Ω → X) (g : Ω → Y) :
    CE μ k f + CE μ (finer k f) g = CE μ k g + CE μ (finer k g) f := by
  rw [←CE_chain,←CE_chain,CE_eq,CE_eq]
  exact mean_eq _ fun _ _ => H_swap _ _ _

lemma CE_split (μ : Law Ω) (ν : Law Γ) (s : Ω → K) (t : Γ → Y) (f : Ω → X) :
    CE (indep μ ν) (fun p => (s p.1,t p.2)) (fun p => f p.1) = CE μ s f := by
  have he : (indep μ ν).H (finer (fun p => (s p.1,t p.2)) (fun p => f p.1)) =
      (indep μ ν).H (fun p => (finer s f p.1,t p.2)) := by
    apply Law.H_congr
    intro x y
    simp [finer,and_assoc,and_left_comm,and_comm]
  rw [CE,CE,he,H_indep,H_indep]
  ring

/-- The actual output has a known key readable from two partial keys.
A prefix label can be read from that output given the partial keys, up
to a bounded tariff. The remaining entropy is measured after giving the
whole prefix for free. -/
theorem join_bound (μ : Law Ω) (ν : Law Γ) (s : Ω → K) (t : Γ → Y) (f : Ω → X)
    {J : Type*} (k : Ω × Γ → J) (g : Ω × Γ → Z)
    (hk : ∀ p q : Ω × Γ, s p.1 = s q.1 → t p.2 = t q.2 → k p = k q)
    {c : ℝ} (hc : CE (indep μ ν) (finer (fun p => (s p.1,t p.2)) g) (fun p => f p.1) ≤ c) :
    CE μ s f + mean μ (fun x => CE ν t (fun y => g (x,y))) ≤ CE (indep μ ν) k g + c := by
  let r (p : Ω × Γ) := (s p.1,t p.2)
  have he := CE_exchange (indep μ ν) r (fun p => f p.1) g
  rw [show CE (indep μ ν) r (fun p => f p.1) = _ from CE_split μ ν s t f] at he
  have hg := CE_coarse (indep μ ν) r k g
    (fun x y e => hk x y (Prod.mk.inj e).1 (Prod.mk.inj e).2)
  have hs := CE_coarse (indep μ ν) (finer Prod.fst (fun p => t p.2))
      (finer r (fun p => f p.1)) g (by
    intro x y e
    simp only [finer,r,(Prod.mk.inj e).1,(Prod.mk.inj e).2])
  rw [CE_on_fst] at hs
  exact (add_le_add_right hs _).trans (he.trans_le (add_le_add hg hc))

end DiagonalDimension
