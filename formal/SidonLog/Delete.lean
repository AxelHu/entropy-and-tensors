import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Lean.Elab.Tactic.Omega

/-! The deletion step after all shifts have been fixed. Recording one
endpoint for each possible nontrivial collision loses at most the number
of records, even when different records name the same endpoint. -/

noncomputable section
open Finset Set

namespace SidonLog.Delete

def IsSidon (A : Set ℕ) : Prop :=
  ∀ a∈A, ∀ b∈A, ∀ c∈A, ∀ e∈A, a+b=c+e →
    (a=c ∧ b=e) ∨ (a=e ∧ b=c)

section
variable {R : ℕ → Type*}
variable (A : ℕ → Finset ℕ) (records : ∀ n, Finset (R n)) (mark : ∀ n, R n → ℕ)

private def erased (n : ℕ) : Finset ℕ := (records n).image (mark n)

private def kept (n : ℕ) : Finset ℕ := A n \ erased records mark n

/-- Keep a prescribed number of live points at each level while preserving
all cross-level and within-level Sidon uniqueness. -/
theorem thin_after_deleting (size : ℕ → ℕ)
    (enough : ∀ n, size n + (records n).card ≤ (A n).card)
    (capture : ∀ i j k l a b c e, a∈A i → b∈A j → c∈A k → e∈A l → a+b=c+e →
      ¬ ((a=c ∧ b=e) ∨ (a=e ∧ b=c)) →
      (∃ r∈records i, mark i r=a) ∨ (∃ r∈records j, mark j r=b) ∨
      (∃ r∈records k, mark k r=c) ∨ (∃ r∈records l, mark l r=e)) :
    ∃ C : ℕ → Finset ℕ, (∀ n, C n⊆A n) ∧
      (∀ n, (C n).card=size n) ∧ IsSidon (⋃ n, (C n : Set ℕ)) := by
  classical
  have card (n : ℕ) : size n≤(kept A records mark n).card := by
    have e : (erased records mark n).card ≤ (records n).card := card_image_le
    have del := card_le_card_sdiff_add_card (s:=A n) (t:=erased records mark n)
    have he := enough n
    dsimp only [kept]
    omega
  choose C hC hc using fun n => exists_subset_card_eq (card n)
  refine ⟨C,fun n => (hC n).trans sdiff_subset,hc,?_⟩
  intro a ha b hb c hC' e he eq
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hC'
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp he
  have ha' := mem_sdiff.mp (hC i hi)
  have hb' := mem_sdiff.mp (hC j hj)
  have hc' := mem_sdiff.mp (hC k hk)
  have he' := mem_sdiff.mp (hC l hl)
  by_contra neg
  rcases capture i j k l a b c e ha'.1 hb'.1 hc'.1 he'.1 eq neg with h|h|h|h
  · exact ha'.2 (mem_image.mpr h)
  · exact hb'.2 (mem_image.mpr h)
  · exact hc'.2 (mem_image.mpr h)
  · exact he'.2 (mem_image.mpr h)

/-- If live levels are disjoint and all retained sizes are positive, the
resulting Sidon union is infinite; every retained value belongs to its
live input layer (so primality, when supplied, is preserved). -/
theorem infinite_after_deleting (size : ℕ → ℕ)
    (enough : ∀ n, size n + (records n).card ≤ (A n).card)
    (positive : ∀ n, 0<size n)
    (disjoint : ∀ i j, i≠j → Disjoint (A i) (A j))
    (capture : ∀ i j k l a b c e, a∈A i → b∈A j → c∈A k → e∈A l → a+b=c+e →
      ¬ ((a=c ∧ b=e) ∨ (a=e ∧ b=c)) →
      (∃ r∈records i, mark i r=a) ∨ (∃ r∈records j, mark j r=b) ∨
      (∃ r∈records k, mark k r=c) ∨ (∃ r∈records l, mark l r=e)) :
    ∃ C : ℕ → Finset ℕ, (∀ n, C n⊆A n) ∧
      (∀ n, (C n).card=size n) ∧ (⋃ n, (C n : Set ℕ)).Infinite ∧
      IsSidon (⋃ n, (C n : Set ℕ)) := by
  obtain ⟨C,hC,hsize,hSidon⟩ := thin_after_deleting A records mark size enough capture
  have hn (n : ℕ) : (C n).Nonempty := Finset.card_pos.mp (by rw [hsize n]; exact positive n)
  let pick (n : ℕ) : ℕ := (hn n).choose
  have hm (n : ℕ) : pick n ∈ C n := (hn n).choose_spec
  have inj : Function.Injective pick := by
    intro i j e
    by_contra ne
    exact (Finset.disjoint_left.mp (disjoint i j ne) (hC i (hm i))) (e.symm ▸ hC j (hm j))
  refine ⟨C,hC,hsize,?_,hSidon⟩
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro x ⟨n,rfl⟩
  exact Set.mem_iUnion.mpr ⟨n,hm n⟩
end

end SidonLog.Delete
