import ExteriorSieve.Interval

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {d r : ℕ} {ι : Type} [Fintype ι] [Finite K] [FiniteDimensional K V]

def shell (H : ι → Submodule K V) (i : ι) (d : ℕ) :=
  univ.filter fun j => cod (H j ⊔ H i) = d

omit [Finite K] [Fintype ι] in
lemma far_lt {H : ι → Submodule K V} (inj : Injective H)
    (hr : ∀ i, cod (H i) = r) {i j : ι} (ne : j ≠ i) : cod (H j ⊔ H i) < r := by
  by_contra! h
  let A := H j ⊔ H i
  have eq (l) (hl : H l ≤ A) : H l = A := by
    apply Submodule.eq_of_le_of_finrank_le hl
    have e := (H l).finrank_quotient_add_finrank
    have a := A.finrank_quotient_add_finrank
    have v : cod (H l) ≤ cod A := (hr l).le.trans h
    unfold cod at v
    omega
  exact ne (inj ((eq j le_sup_left).trans (eq i le_sup_right).symm))

lemma shell_bound {H : ι → Submodule K V} (inj : Injective H)
    (hr : ∀ i, cod (H i) = r) (i : ι) (hd : d ≤ r) :
    (shell H i d).card * Nat.card K ^ ((r-d)*(r-d) + d*d) ≤
      Nat.card K ^ ((finrank K V-d)*(r-d) + (r-d) + (r*d+d)) := by
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Submodule K V) := Finite.of_injective
    (fun s : Submodule K V => (s : Set V)) SetLike.coe_injective
  let B := {Z : Submodule K V // H i ≤ Z ∧ cod Z = d}
  let P := fun j => cod (H j ⊔ H i) = d
  let Q := fun z : B => fun j => H j ≤ z.val
  have cover (j) (e : P j) : ∃ z, Q z j :=
    ⟨⟨H j ⊔ H i, le_sup_right, e⟩,le_sup_left⟩
  have bnd (z : B) :
      Nat.card {j // Q z j} * Nat.card K ^ ((r-d)*(r-d)) ≤
        Nat.card K ^ ((finrank K V-d)*(r-d) + (r-d)) := by
    have e : finrank K z.val = finrank K V - d := by
      have a := z.val.finrank_quotient_add_finrank
      have b := z.property.2
      unfold cod at b
      omega
    rw [←e]
    exact subspace_bound (fun j : {j // Q z j} => H j.val)
      (inj.comp Subtype.val_injective) (fun j => j.property)
      (fun j => by rw [hr,z.property.2,Nat.sub_add_cancel hd])
  have c := scaled_union P Q (pow_pos Nat.card_pos _) cover bnd
  have cb : Nat.card B * Nat.card K ^ (d*d) ≤ Nat.card K ^ (r*d+d) := by
    rw [←hr i]
    exact kernel_bound (A := H i) (fun z : B => z.val)
      Subtype.val_injective (fun z => z.property.1) (fun z => z.property.2)
  have eq : Nat.card {j // P j} = (shell H i d).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  rw [eq] at c
  rw [mul_comm (Nat.card B)] at c
  rw [pow_add,←mul_assoc,pow_add _ (_ + (r-d))]
  exact (Nat.mul_le_mul_right _ c).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ cb)

end ExteriorSieve
end
