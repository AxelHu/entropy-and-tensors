import ValuedHulls.Fractional
import Mathlib.RingTheory.Valuation.Basic

/-! A direct redundancy argument in a valued field. The trace can be arbitrary:
the rejected witnesses and common point are the only points used. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

namespace Trace

variable {I D K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype I] [DecidableEq I] [Fintype D]

def VConvex (ν : Valuation K Γ) (U : Set (D → K)) :=
  ∀ y ∈ U, ∀ {J : Type} (S : Finset J) (f : J → D → K), (∀ i ∈ S, f i ∈ U) →
    ∀ t : J → K, (∀ i ∈ S, ν (t i) ≤ 1) →
      y + ∑ i ∈ S, t i • (f i - y) ∈ U

lemma dependence (ν : Valuation K Γ) (w : I → D → K)
    (h : Fintype.card D < Fintype.card I) :
    ∃ i, ∃ t : I → K, (∀ j, ν (t j) ≤ 1) ∧
      w i = ∑ j ∈ univ.erase i, t j • w j := by
  have hn : ¬LinearIndependent K w := by
    intro hl
    have hu := hl.fintype_card_le_finrank
    rw [Module.finrank_pi] at hu
    exact h.not_ge hu
  obtain ⟨a,ha,k,hk⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨i,hi,hm⟩ := exists_max_image univ (fun j => ν (a j)) ⟨k,mem_univ _⟩
  have hp := (ν.pos_iff.mpr hk).trans_le (hm _ (mem_univ _))
  refine ⟨i,fun j => -a j / a i,?_,?_⟩
  · intro j
    rw [ν.map_div,ν.map_neg,div_le_one₀ hp]
    exact hm _ (mem_univ _)
  rw [← sum_erase_add _ _ hi,add_comm] at ha
  have e := congrArg ((a i)⁻¹ • ·) (eq_neg_of_add_eq_zero_left ha)
  dsimp only at e ⊢
  rw [smul_smul,inv_mul_cancel₀ (ν.pos_iff.mp hp),one_smul,smul_neg,
      smul_sum,← sum_neg_distrib] at e
  rw [e]
  refine sum_congr rfl ?_
  intro j _
  rw [smul_smul,← neg_smul,neg_div,div_eq_mul_inv,mul_comm]

def restrict (U : I → Set (D → K)) (Y : Set (D → K)) (i : I) :=
  {x : Y | x.val ∈ U i}

omit [Fintype I] in
lemma redundant_at {ν : Valuation K Γ} {U : I → Set (D → K)}
    (hu : ∀ i, VConvex ν (U i)) (Y : Set (D → K)) :
    Redundant (restrict U Y) (Fintype.card D) := by
  intro S hs hx
  obtain ⟨y,hy⟩ := hx
  by_contra! h
  have hw (i : S) : ∃ z : Y, z ∈ Shared (restrict U Y) (S.erase i.val) ∧
      z.val ∉ U i := Set.not_subset.mp (h _ i.property)
  choose z hz hnot using hw
  have hsize : Fintype.card D < Fintype.card ↥S := by rw [Fintype.card_coe,hs]; omega
  obtain ⟨i,t,ht,he⟩ := dependence ν (fun j => (z j).val - y.val) hsize
  apply hnot i
  rw [sub_eq_iff_eq_add'.mp he]
  apply hu _ _ (hy i.val i.property) _ (fun j => (z j).val) _ t (fun j _ => ht j)
  intro j hj
  have hne : i.val ≠ j.val := fun h => (mem_erase.mp hj).1 (Subtype.ext h.symm)
  exact hz j i.val (mem_erase.mpr ⟨hne,i.property⟩)

theorem valued_fractional {ν : Valuation K Γ} {U : I → Set (D → K)}
    (hu : ∀ i, VConvex ν (U i)) (Y : Set (D → K)) {r : ℕ}
    (hr : ∀ x : Y, #(labels (restrict U Y) x) ≤ r)
    (hd : Fintype.card D ≤ r) (hn : r ≤ Fintype.card I) :
    (Fintype.card I - r + Fintype.card D).choose (Fintype.card D + 1)
      ≤ #(bad (restrict U Y) (Fintype.card D)) :=
  fractional (redundant_at hu Y) hr hd hn

#print axioms valued_fractional

end Trace

end ValuedHulls
