import ValuedHulls.Interpolation

/-! A sharp finite fractional Helly bound from redundancy alone.
No topological assumption is imposed on the nerve. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Trace
variable {I E : Type*} [Fintype I] [DecidableEq I] {U : I → Set E}
  {W : Finset I} {d r : ℕ}

def rows (U : I → Set E) (t : I → ℚ) (W : Finset I) (d : ℕ)
    (T : ↥(powersetCard (d+1) W)) (S : ↥(bad U d)) : ℚ := entry t W T S

lemma independent (h : Redundant U d) (hr : ∀ x, #(labels U x) ≤ r)
    (hw : #W + r = Fintype.card I + d) (h' : r < Fintype.card I)
    {t : I → ℚ} (ht : Function.Injective t) : LinearIndependent ℚ (rows U t W d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg T
  have hf (S) (hs : S ∈ bad U d) : comb t g S = 0 := by
    have e := congrFun hg ⟨S,hs⟩
    simpa [Finset.sum_apply,Pi.smul_apply,rows,comb] using e
  have e := detect h hr ht (f:=comb t g) (fun S _ => comb_slice t hw h' g S) hf
    T.val (mem_powersetCard.mp T.property).2
  rw [comb,Finset.sum_eq_single T] at e
  · exact (mul_eq_zero.mp e).resolve_right (entry_diag ht _ _)
  · intro Y _ hy
    rw [entry_off t T Y hy,mul_zero]
  simp

theorem fractional (h : Redundant U d) (hr : ∀ x, #(labels U x) ≤ r)
    (hd : d ≤ r) (hn : r ≤ Fintype.card I) :
    (Fintype.card I - r + d).choose (d+1) ≤ #(bad U d) := by
  rcases hn.eq_or_lt with h' | h'
  · simp [h']
  have hW : Fintype.card I - r + d ≤ #(univ : Finset I) := by rw [card_univ]; omega
  obtain ⟨W,_,hw⟩ := exists_subset_card_eq hW
  let t := fun i : I => ((Fintype.equivFin I i).val : ℚ)
  have ht : Function.Injective t := by
    intro i j he
    apply (Fintype.equivFin I).injective
    exact Fin.ext (Nat.cast_injective (R:=ℚ) he)
  have hv : #W + r = Fintype.card I + d := by omega
  have hu := (independent h hr hv h' ht).fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe,card_powersetCard,hw] using hu

#print axioms fractional
end Trace

end ValuedHulls
