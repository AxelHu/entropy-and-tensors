import ValuedHulls.Detect

/-! A diagonal interpolation family on the (d+1)-subsets of a smaller alphabet. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Trace
open Polynomial

variable {I : Type*} [DecidableEq I] {W S T : Finset I} {d r : ℕ}

def cut (t : I → ℚ) (W T : Finset I) : ℚ[X] :=
  ∏ y ∈ W \ T, (X - C (t y))

def entry (t : I → ℚ) (W T S : Finset I) : ℚ :=
  ∏ x ∈ S, (cut t W T).eval (t x)

lemma cut_degree (t : I → ℚ) (ht : T ∈ powersetCard (d+1) W) :
    (cut t W T).natDegree ≤ #W - (d+1) := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  apply (natDegree_prod_le _ _).trans
  simp [card_sdiff_of_subset hs,hc]

lemma entry_diag {t : I → ℚ} (ht : Function.Injective t) (W T : Finset I) :
    entry t W T T ≠ 0 := by
  unfold entry cut
  apply prod_ne_zero_iff.mpr
  intro x hx
  rw [eval_prod]
  refine prod_ne_zero_iff.mpr ?_
  intro y hy
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun e => (mem_sdiff.mp hy).2 (ht e ▸ hx)

lemma entry_off (t : I → ℚ) (S T : ↥(powersetCard (d+1) W)) (he : T ≠ S) :
    entry t W T S = 0 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp S.property
  have hne : ¬ S.val ⊆ T.val := by
    intro h
    apply he
    exact Subtype.ext (eq_of_subset_of_card_le h
      ((mem_powersetCard.mp T.property).2.trans hc.symm).le).symm
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr hne
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  unfold entry
  refine Finset.prod_eq_zero hx ?_
  rw [cut,eval_prod]
  exact Finset.prod_eq_zero (mem_sdiff.mpr ⟨hs hx,hx'⟩) (by simp)

def comb (t : I → ℚ) (g : ↥(powersetCard (d+1) W) → ℚ) (S : Finset I) :=
  ∑ T, g T * entry t W T S

lemma comb_slice [Fintype I] (t : I → ℚ) {W : Finset I}
    (hw : #W + r = Fintype.card I + d) (hr : r < Fintype.card I)
    (g : ↥(powersetCard (d+1) W) → ℚ) (S : Finset I) :
    ∃ P : ℚ[X], P.natDegree + r < Fintype.card I ∧
        ∀ j ∉ S, P.eval (t j) = comb t g (insert j S) := by
  let Q := fun T : ↥(powersetCard (d+1) W) =>
    C (g T * entry t W T S) * cut t W T
  refine ⟨∑ T, Q T,?_,?_⟩
  · have he : (∑ T, Q T).natDegree ≤ #W - (d+1) :=
      natDegree_sum_le_of_forall_le _ _ fun T _ =>
        (natDegree_C_mul_le _ _).trans (cut_degree _ T.property)
    omega
  intro j hj
  rw [eval_finset_sum,comb]
  refine sum_congr rfl ?_
  intro T _
  simp only [Q,eval_mul,eval_C,entry,prod_insert hj]
  ring

end Trace

end ValuedHulls
