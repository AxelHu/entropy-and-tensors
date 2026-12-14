import DigitTPP.Sets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-! Translate geometry for the triple product property. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] {x : I → G} {y : J → G} {z : K → G}

lemma rotate (H : UniqueTriple x y z) : UniqueTriple y z x := by
  intro j j' k k' i i' e
  obtain ⟨hi,hj,hk⟩ := H i i' j j' k k' (by
    rw [mul_assoc]
    exact mul_eq_one_comm.mp e)
  exact ⟨hj,hk,hi⟩

lemma flip (H : UniqueTriple x y z) : UniqueTriple x z y := by
  intro i i' k k' j j' e
  have f := congrArg Inv.inv e
  simp only [mul_inv_rev, inv_inv, inv_one] at f
  obtain ⟨hj,hk,hi⟩ := rotate H j' j k' k i' i (by rw [mul_assoc]; exact f)
  exact ⟨hi.symm,hk.symm,hj.symm⟩

lemma edge (H : UniqueTriple x y z) (g h : G) (j : J) (k : K) (e : z k * g = y j * h)
    {i i' : I} {j' : J} {k' : K}
    (f : (x i)⁻¹ * (z k' * g) = (x i')⁻¹ * (y j' * h)) :
    i = i' ∧ j' = j ∧ k = k' := by
  apply H
  have h' : h = (y j)⁻¹ * (z k * g) := by rw [e]; group
  rw [h'] at f
  rw [← mul_inv_eq_one] at f
  have h'' := congrArg (fun w => (x i) * w * (x i)⁻¹) f
  group at h''
  rw [← inv_eq_one]
  group
  exact h''

lemma pairs [Nonempty J] (H : UniqueTriple x y z) (g : G) :
    Function.Injective (fun p : I × K => (x p.1)⁻¹ * (z p.2 * g)) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ e
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨hi,_,hk⟩ := edge H g ((y j)⁻¹ * (z k' * g)) j k' (by group)
    (i := i) (i' := i') (j' := j) (k' := k) (by rw [mul_inv_cancel_left]; exact e)
  exact Prod.ext hi hk.symm

variable [DecidableEq G] [Fintype I]
def cell (x : I → G) (s : G) : Finset G := univ.image (fun i => (x i)⁻¹ * s)

variable [Fintype K]
def bag (x : I → G) (z : K → G) (g : G) : Finset G :=
  univ.image (fun p : I × K => (x p.1)⁻¹ * (z p.2 * g))

@[simp] lemma in_bag {g w : G} : w ∈ bag x z g ↔ ∃ i k, (x i)⁻¹ * (z k * g) = w := by
  simp [bag]

@[simp] lemma in_cell {s w : G} : w ∈ cell x s ↔ ∃ i, (x i)⁻¹ * s = w := by
  simp [cell]

lemma cell_in (x : I → G) (z : K → G) (g : G) (k : K) :
    cell x (z k * g) ⊆ bag x z g := by
  intro w hw
  obtain ⟨i,hi⟩ := in_cell.mp hw
  exact in_bag.mpr ⟨i,k,hi⟩

lemma size_bag [Nonempty J] (H : UniqueTriple x y z) (g : G) :
    (bag x z g).card = card I * card K := by
  rw [bag, card_image_of_injective _ (pairs H g), card_univ, Fintype.card_prod]

omit [Fintype K] in
lemma size_cell [Nonempty J] (H : UniqueTriple x y z) (g : G) (k : K) :
    (cell x (z k * g)).card = card I := by
  rw [cell, card_image_of_injective, card_univ]
  intro i i' e
  exact congrArg Prod.fst (pairs H g (a₁ := (i,k)) (a₂ := (i',k)) e)

variable [Fintype J]
lemma overlap (H : UniqueTriple x y z) (g h : G) (j : J) (k : K)
    (e : z k * g = y j * h) :
    bag x z g ∩ bag x y h = cell x (z k * g) := by
  apply Subset.antisymm
  · intro w hw
    obtain ⟨hw₁,hw₂⟩ := mem_inter.mp hw
    obtain ⟨i,k',rfl⟩ := in_bag.mp hw₁
    obtain ⟨i',j',f⟩ := in_bag.mp hw₂
    obtain ⟨_,_,rfl⟩ := edge H g h j k e f.symm
    exact in_cell.mpr ⟨i,rfl⟩
  · exact subset_inter (cell_in _ _ _ _) (by rw [e]; exact cell_in _ _ _ _)

end NeumannGap
