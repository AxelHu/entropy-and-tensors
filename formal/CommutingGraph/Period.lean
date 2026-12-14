import CommutingGraph.Exterior

/-! Constancy on coset boxes without a normality assumption on their common period. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable {V : Type*} [DecidableEq V]

def period (U J N : Subgroup H) :=
  U ≤ J ∧ ∀ x ∈ U, ∀ y ∈ J, ⁅x,y⁆ ∈ N

variable {U J N : Subgroup H} {a b x : H}

lemma period_move (h : stable J N) (hp : period U J N) (ha : a ∈ J)
    (hx : x ∈ J) (he : (a : H ⧸ U) = b) (hc : ⁅a,x⁆ ∈ N) : ⁅b,x⁆ ∈ N := by
  have hm := N.mul_mem (h a ha _ (hp.2 _ (QuotientGroup.eq.mp he) _ hx)) hc
  convert hm using 1
  simp only [commutatorElement_def];group

omit [DecidableEq V] in
lemma period_valid (h : stable J N) (hp : period U J N)
    {f g : V → H} (he : ∀ i, (f i : H ⧸ U) = g i)
    {E : Finset (V × V)} (hv : valid J N ∅ E f) : valid J N ∅ E g := by
  have hg : inside J g := fun i => by
    simpa using J.mul_mem (hv.1 i) (hp.1 (QuotientGroup.eq.mp (he i)))
  refine ⟨hg,by simp [holds],fun e he' => ?_⟩
  have h₁ := period_move h hp (hv.1 e.1) (hv.1 e.2) (he e.1) (hv.2.2 e he')
  exact swapped (period_move h hp (hv.1 e.2) (hg e.1) (he e.2) (swapped h₁))

omit [DecidableEq V] in
lemma period_iff (h : stable J N) (hp : period U J N) (E : Finset (V × V)) (f : V → H) :
    valid J N ∅ E f ↔ valid J N ∅ E (fun i => (f i : H ⧸ U).out) := by
  exact ⟨period_valid h hp fun _ => (QuotientGroup.out_eq' _).symm,
    period_valid h hp fun _ => QuotientGroup.out_eq' _⟩

def splitLabels (U : Subgroup H) (V : Type*) :
    (V → H) ≃ (V → H ⧸ U) × (V → U) :=
  ((Equiv.refl V).arrowCongr Subgroup.groupEquivQuotientProdSubgroup).trans
    (Equiv.arrowProdEquivProdArrow V (fun _ => H ⧸ U) (fun _ => U))

omit [DecidableEq V] in
lemma splitLabels_fst (U : Subgroup H) (f : V → H) :
    (splitLabels U V f).1 = fun i => (f i : H ⧸ U) := rfl

variable [Fintype H] [Fintype V]

lemma coset_mean (U : Subgroup H) (g : (V → H ⧸ U) → ℝ) :
    (𝔼 f : V → H, g (fun i => (f i : H ⧸ U))) = 𝔼 f, g f := by
  calc
    _ = 𝔼 p : (V → H ⧸ U) × (V → U), g p.1 :=
      Fintype.expect_equiv (splitLabels U V) _ _ (fun _ => rfl)
    _ = 𝔼 f, g f := by
      rw [←Finset.univ_product_univ,Finset.expect_product]
      simp only [Finset.expect_const Finset.univ_nonempty]

end CommutingGraph
