import FactorialThreshold.Concentration

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable [Finite K] {y : ℕ}

lemma count_layer (hn : finrank K V ≤ n) (hd : ∀ f ∈ F, arank f = d)
    (hF : ∀ f ∈ F, f ∈ L) (hm : finrank K L ≤ a*y)
    (hc : Cap L (2*a)) (hy : 0 < y) :
    F.card ≤ Nat.card K ^ ((a+128*y)*d) := by
  induction n using Nat.strong_induction_on generalizing V d with
  | h n ih =>
    by_cases hzero : d = 0
    · have hx (f) (hf : f ∈ F) : f = 0 := by
        by_contra hf'
        have h1 : 2 ≤ arank f := height (blade f) hf'
        have := hd f hf
        omega
      rw [hzero,mul_zero,pow_zero]
      exact card_le_one.mpr fun f hf g hg => (hx f hf).trans (hx g hg).symm
    have hp : 0 < d := by omega
    by_cases hdy : y ≤ d
    · apply (elements_of hF).trans
      exact Nat.pow_le_pow_right Nat.card_pos (hm.trans (Nat.mul_le_mul (by omega) hdy))
    have ht : Smaller L a y := by
      intro J hj hc' Y hY t hT
      have h1 : finrank K J < n := by have := cod_add J;omega
      have h2 : finrank K (residue J L) ≤ a*y := by have := lost_eq J L;omega
      exact ih _ h1 le_rfl hT hY h2 hc'
    have hd' := le_of_not_ge hdy
    obtain ⟨N,hN,hlo,hhi⟩ := choose_steps hp hd'
    by_cases ha : ∀ A : Submodule K V, cod A ≤ N*d →
        F.card ≤ 2*(F.filter (fun f => cod (rad f ⊔ A) ≤ d/8)).card
    · exact frugal_bound hd hF hm (incremental hc hF hd hp hd' hm ht) hp hy hN hlo hhi ha
    push Not at ha
    obtain ⟨A,hA,hb⟩ := ha
    exact dense_case hc hF hd hp hd' hm ht (hA.trans hhi) hb

/-- Dimension-free bound for rank-d forms in a space L with cap 2a.
The cap means restriction to any codimension-c subspace loses at
most 2ac dimensions. One can take y = ceil(dim L / a) for nonzero L.
No restriction is made on the ambient dimension or field characteristic. -/
theorem rank_layer (hd : ∀ f ∈ F, arank f = d)
    (hF : ∀ f ∈ F, f ∈ L) (hm : finrank K L ≤ a*y)
    (hc : Cap L (2*a)) (hy : 0 < y) :
    F.card ≤ Nat.card K ^ ((a+128*y)*d) :=
  count_layer le_rfl hd hF hm hc hy


end FactorialThreshold
end
