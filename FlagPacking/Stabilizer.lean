import FlagPacking.Atom
import Mathlib.Algebra.Group.Subgroup.Defs

/-! The original three sets, after normalization, are set stabilizers. -/
namespace FlagPacking
open NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}
variable [Nonempty I] [Nonempty J] [Nonempty K]

def Normalized (x : I → G) : Prop := ∃ i, x i = 1

omit [Fintype I] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K]
  [Fintype G] [DecidableEq G] in
lemma translate (H : UniqueTriple x y z) (r s t : G) :
    UniqueTriple (fun i => x i*r) (fun j => y j*s) (fun k => z k*t) := by
  intro i i' j j' k k' e
  apply H
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using e

omit [Fintype G] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma Normalized.self (d : Normalized x) (t : G) : t ∈ cell x t := by
  obtain ⟨i,hi⟩ := d
  exact in_cell.mpr ⟨i,by rw [hi,inv_one,one_mul]⟩

omit [Fintype G] [Fintype I] [Fintype J] [Fintype K] [Nonempty K] [DecidableEq G] in
lemma inj_z (H : UniqueTriple x y z) : Function.Injective z := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro k k' e
  exact congrArg Prod.snd (pairs H 1 (a₁ := (i,k)) (a₂ := (i,k')) (by simp [e]))

def stab (A : Finset G) : Subgroup G where
  carrier := {g | ∀ w, w ∈ A ↔ w*g ∈ A}
  one_mem' := by simp
  mul_mem' {g h} hg hh w := by
    rw [← mul_assoc]
    exact (hg w).trans (hh (w*g))
  inv_mem' {g} hg w := by
    simpa only [inv_mul_cancel_right] using (hg (w*g⁻¹)).symm

omit [Fintype G] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma stab_cell {t g : G} : g ∈ stab (cell x t) ↔ cell x (t*g) = cell x t := by
  constructor
  · intro h
    ext w
    have u := (right_cell (x := x) (w*g⁻¹) t g).symm.trans (h _)
    simpa only [inv_mul_cancel_right] using u
  intro h w
  have u := right_cell (x := x) w t g
  rwa [h] at u

omit [Fintype G] [Fintype J] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma stab_bag {t g : G} : g ∈ stab (bag x z t) ↔ bag x z (t*g) = bag x z t := by
  constructor
  · intro h
    ext w
    have u := (right_bag (x := x) (z := z) (w*g⁻¹) t g).symm.trans (h _)
    simpa only [inv_mul_cancel_right] using u
  intro h w
  have u := right_bag (x := x) (z := z) w t g
  rwa [h] at u

def Atomic (x : I → G) : Prop := ∀ ⦃t r w : G⦄, w ∈ cell x t → w ∈ cell x r →
  cell x t = cell x r

omit [Fintype G] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma Atomic.stabilizer (A : Atomic x) (d : Normalized x)
    (g : G) : g ∈ stab (cell x 1) ↔ ∃ i, x i = g := by
  rw [← (stab (cell x 1)).inv_mem_iff,stab_cell,one_mul]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := in_cell.mp (h.subset (d.self g⁻¹))
    exact ⟨i,by simpa using hi⟩
  rintro ⟨i,rfl⟩
  exact A (d.self (x i)⁻¹) (in_cell.mpr ⟨i,by rw [mul_one]⟩)

lemma first_stab (H : UniqueTriple x y z) (ht : Sharp G I J K) (d : Normalized x)
    (g : G) : g ∈ stab (cell x 1) ↔ ∃ i, x i = g :=
  Atomic.stabilizer (fun _ _ _ => partition H ht) d g

omit [Fintype G] [Fintype J] [Fintype K] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma atomic_of_subgroup (L : Subgroup G) (e : ∀ g, g ∈ L ↔ ∃ i, x i = g) : Atomic x := by
  have cell_iff (g t : G) : g ∈ cell x t ↔ g*t⁻¹ ∈ L := by
    rw [← L.inv_mem_iff,e,in_cell]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,by group⟩
    rintro ⟨i,h⟩
    exact ⟨i,by rw [h];group⟩
  intro t r w ht hr
  rw [cell_iff] at ht hr
  ext g
  rw [cell_iff,cell_iff]
  have imp (u v : G) (hu : w*u⁻¹ ∈ L) (hv : w*v⁻¹ ∈ L) (hg : g*u⁻¹ ∈ L) :
      g*v⁻¹ ∈ L := by
    have h := L.mul_mem (L.mul_mem hg (L.inv_mem hu)) hv
    group at h ⊢
    exact h
  exact ⟨imp t r ht hr,imp r t hr ht⟩

omit [Nonempty I] [Nonempty K] [Fintype J] in
lemma in_zero (H : UniqueTriple x y z) (g : G) :
    g ∈ zone (card I) (p x z) 0 ↔ g ∈ stab (bag x z 1) := by
  rw [mem,mul_zero,Nat.le_zero,p,card_eq_zero,sdiff_eq_empty_iff_subset,
    stab_bag,one_mul]
  exact ⟨fun h => eq_of_subset_of_card_le h (by rw [size_bag H,size_bag H]),Eq.subset⟩

lemma third_stab (H : UniqueTriple x y z) (ht : Sharp G I J K) (d : Normalized z)
    (g : G) : g ∈ stab (bag x z 1) ↔ ∃ k, z k = g := by
  have h : univ.image z ⊆ zone (card I) (p x z) 0 := by
    intro u hu
    obtain ⟨k,_,rfl⟩ := mem_image.mp hu
    obtain ⟨l,hl⟩ := d
    rw [in_zero H,stab_bag,one_mul]
    simpa [hl] using anchor H ht.toPacked l k
  have f := eq_of_subset_of_card_le h (by
    rw [card_image_of_injective _ (inj_z H),card_univ]
    exact le_of_eq (stabilizer_size H ht))
  rw [← in_zero H,← f]
  simp

lemma second_stab (H : UniqueTriple x y z) (ht : Sharp G I J K) (d : Normalized y)
    (g : G) : g ∈ stab (bag x y 1) ↔ ∃ j, y j = g := third_stab (flip H) ht.flip d g

end FlagPacking
