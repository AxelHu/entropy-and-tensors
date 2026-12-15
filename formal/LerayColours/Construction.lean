import LerayColours.Branches
import LerayColours.One
import LerayColours.Boundary

/-! A centre of r marked labels with b private labels per row. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

namespace Example

abbrev G (r b : ℕ) := Fin r × Fin (b+1)
variable {r b : ℕ} {i j : Fin r} {x : G r b} {S : Finset (G r b)}

def C (r b : ℕ) : Finset (G r b) := univ ×ˢ {0}

def B (b : ℕ) (i : Fin r) : Finset (G r b) := {i} ×ˢ (univ.erase 0)

def E (b : ℕ) (i : Fin r) : Finset (G r b) := (C r b).erase (i,0) ∪ B b i

def K (r b : ℕ) : Family (G r b) := (branch (C r b) (E b) univ)ᶜ

@[simp] lemma inC : x ∈ C r b ↔ x.2 = 0 := by rw [C,mem_product]; simp

@[simp] lemma inB : x ∈ B b i ↔ x.1 = i ∧ x.2 ≠ 0 := by rw [B,mem_product]; simp

@[simp] lemma inE : x ∈ E b i ↔ (x ≠ (i,0) ∧ x.2 = 0) ∨ (x.1 = i ∧ x.2 ≠ 0) := by
  simp [E]

@[simp] lemma sizeC (r b : ℕ) : #(C r b) = r := by simp [C]
@[simp] lemma sizeB (b : ℕ) (i : Fin r) : #(B b i) = b := by simp [B]

lemma apart (b : ℕ) (i : Fin r) : Disjoint (C r b) (B b i) :=
  disjoint_left.mpr fun _ hx hy => (inB.mp hy).2 (inC.mp hx)

lemma sizeE (b : ℕ) (i : Fin r) : #(E b i) = r-1+b := by
  rw [E,card_union_of_disjoint (Disjoint.mono_left (erase_subset _ _) (apart _ _)),
    card_erase_of_mem (by simp),sizeC,sizeB]

lemma sizeCE (b : ℕ) (i : Fin r) : #(C r b ∪ E b i) = r+b := by
  rw [E,← union_assoc,union_eq_left.mpr (erase_subset _ _),
    card_union_of_disjoint (apart _ _),sizeC,sizeB]

lemma marked (b : ℕ) (i j : Fin r) (hn : i ≠ j) : C r b ⊆ E b i ∪ E b j := by
  intro x hx
  rw [mem_union,inE,inE]
  by_cases he : x = (i,0)
  · subst x
    exact .inr (.inl ⟨fun h => hn (congrArg Prod.fst h),rfl⟩)
  exact .inl (.inl ⟨he,inC.mp hx⟩)

theorem example_reg (k : Type*) [Field k] {d : ℕ}
    (hr : 1 ≤ r) (hb : 1 ≤ b) (hd : r + b = d+2) :
    Lower (K r b) ∧ Regular k (K r b) d := by
  have hu := branch_upper (C r b) (E b) univ
  refine ⟨fun _ _ e hn hp => hn (hu e hp),Regular.flip hu ?_⟩
  exact star_bound _ _ _ _ (by rw [sizeC];omega) (fun i => by rw [sizeE];omega)
    (fun i => by rw [sizeCE];omega) (marked b)

end Example

end LerayColours
