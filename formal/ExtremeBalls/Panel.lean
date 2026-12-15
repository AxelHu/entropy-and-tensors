import ExtremeBalls.Fan
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Powerset

/-! The label set consists of anchors and a separate fan over every n-element panel. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V : Type} [DecidableEq V] [Fintype V]
abbrev Panel (A : Finset V) (n : ℕ) := ↥(A.powersetCard n)
abbrev Label (A : Finset V) (n : ℕ) := ↥A ⊕ Σ I : Panel A n, Fan I.val

variable {A : Finset V} {n k : ℕ}

omit [DecidableEq V] [Fintype V] in
lemma panel_size (I : Panel A n) : #I.val = n := (mem_powersetCard.mp I.property).2

omit [DecidableEq V] [Fintype V] in
lemma panel_sub (I : Panel A n) : I.val ⊆ A := (mem_powersetCard.mp I.property).1

theorem label_count (A : Finset V) (n : ℕ) : Fintype.card (Label A n) =
    #A+(#A).choose n * (Fintype.card V-n+1) := by
  have hf (I : Panel A n) : Fintype.card (Fan I.val) = Fintype.card V-n+1 := by
    rw [Fintype.card_option,Fintype.card_coe,card_compl,panel_size]
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_coe]
  simp only [hf,sum_const,smul_eq_mul,card_univ,Fintype.card_coe,card_powersetCard]

lemma outside (hs : n < Fintype.card V) (I : Panel A n) : I.valᶜ.Nonempty := by
  rw [← card_pos,card_compl,panel_size]
  omega

def omitSet (A : Finset V) (n : ℕ) (J : Finset V) : Finset (Label A n) :=
  ((A \ J).subtype (· ∈ A)).map Function.Embedding.inl

lemma omit_count {J : Finset V} (hj : J ⊆ A) :
    #(omitSet A n J) = #A - #J := by
  rw [omitSet,card_map,card_subtype,filter_true_of_mem (fun _ h => (mem_sdiff.mp h).1),
    card_sdiff_of_subset hj]

@[simp] lemma omit_anchor (i : ↥A) (J : Finset V) :
    Sum.inl i ∈ omitSet A n J ↔ i.val ∉ J := by
  simp [omitSet]

@[simp] lemma omit_point (w : Σ I : Panel A n, Fan I.val) (J : Finset V) :
    Sum.inr w ∉ omitSet A n J := by simp [omitSet]

lemma retained {D : Finset (Label A n)} (ha : #A=n+k) (hd : #D ≤ k) :
    (∃ I : Panel A n, D=omitSet A n I.val) ∨
    ∃ J ⊆ A, #J=n+1 ∧ ∀ i : ↥A, i.val ∈ J → Sum.inl i ∉ D := by
  let U := A.filter fun v => ∃ h : v ∈ A, Sum.inl ⟨v,h⟩ ∉ D
  have hu : U ⊆ A := filter_subset _ _
  have hm (i : ↥A) : i.val ∈ U ↔ Sum.inl i ∉ D := by simp [U,i.property]
  have hs : omitSet A n U ⊆ D := by
    intro z hz
    cases z with
    | inr w => exact (omit_point w U hz).elim
    | inl i => exact by_contra fun e => omit_anchor i U |>.mp hz <| (hm i).mpr e
  have he := card_le_card hs
  rw [omit_count hu] at he
  rcases le_or_gt (#U) n with h|h
  · left
    refine ⟨⟨U,mem_powersetCard.mpr ⟨hu,by omega⟩⟩,?_⟩
    exact (eq_of_subset_of_card_le hs (by rw [omit_count hu]; omega)).symm
  right
  obtain ⟨J,_,hj,hh⟩ := exists_subsuperset_card_eq (empty_subset U) (by simp : #((∅:Finset V)) ≤ n+1) h
  exact ⟨J,hj.trans hu,hh,fun i hi => (hm i).mp (hj hi)⟩

end ExtremeBalls
