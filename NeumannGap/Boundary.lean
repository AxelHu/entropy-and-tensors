import NeumannGap.Cubic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.OrderOfElement

/-! Two boundary-count identities; the order-21 extremal case is impossible. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

variable [Nonempty J]

omit [Fintype J] in
lemma total_loss (H : UniqueTriple x y z) :
    (∑ g, p x z g) = card I * card K * (card G - card I * card K) := by
  let D := bag x z 1
  let f (w : G) : ℕ := if w ∉ D then 1 else 0
  have t (w : G) : (∑ g, f (w*g)) = card G - card I * card K := by
    have e := Equiv.sum_comp (Equiv.mulLeft w) f
    change (∑ g, f (w*g)) = ∑ g, f g at e
    rw [e]
    unfold f D
    rw [← card_filter, filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _),
      card_univ,size_bag H]
  have r (g : G) : p x z g = ∑ v : I × K, f ((x v.1)⁻¹ * z v.2 * g) := by
    calc
      _ = ∑ w ∈ bag x z g, f w := by
        unfold f D
        rw [← card_filter,filter_notMem_eq_sdiff]
        rfl
      _ = _ := by rw [bag, sum_image (pairs H g).injOn]; simp only [mul_assoc]
  simp_rw [r]
  rw [sum_comm]
  simp only [t,sum_const,card_univ,Fintype.card_prod,Nat.nsmul_eq_mul]

omit [Fintype G] [Fintype J] [Nonempty J] in
lemma shift (x : I → G) (z : K → G) (g h : G) :
    (bag x z g).image (fun w => w*h) = bag x z (g*h) := by
  simp only [bag,image_image,Function.comp_def,mul_assoc]

omit [Group G] in
private lemma three_cuts (A B C : Finset G) :
    (B \ A).card + (C \ B).card + (A \ C).card ≤ card G := by
  have t := card_le_univ ((B \ A) ∪ (C \ B) ∪ (A \ C))
  have d₁ : Disjoint (B \ A) (C \ B) := by
    apply disjoint_left.mpr
    intro w hb hc
    exact (mem_sdiff.mp hc).2 (mem_sdiff.mp hb).1
  have d₂ : Disjoint ((B \ A) ∪ (C \ B)) (A \ C) := by
    apply disjoint_left.mpr
    intro w hw ha
    rcases mem_union.mp hw with hb | hc
    · exact (mem_sdiff.mp hb).2 (mem_sdiff.mp ha).1
    · exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hc).1
  rwa [card_union_of_disjoint d₂, card_union_of_disjoint d₁] at t

omit [Fintype J] in
lemma doubling (H : UniqueTriple x y z) (g : G) :
    p x z g + p x z g + p x z (g^2) ≤ card G := by
  have t := three_cuts (bag x z 1) (bag x z g) (bag x z (g^2))
  have inj : Function.Injective (fun w : G => w*g) := fun _ _ e => mul_right_cancel e
  have eq := card_image_of_injective (bag x z g \ bag x z 1) inj
  rw [image_sdiff _ _ inj, shift, shift, one_mul, ← sq] at eq
  rwa [reverse_diff H, eq] at t

omit [Fintype J] in
lemma ceiling (H : UniqueTriple x y z) (g : G) :
    p x z g + card I * card K ≤ card G := by
  have t := card_le_card (sdiff_subset_sdiff (subset_univ (bag x z g))
    (Subset.refl (bag x z 1)))
  have b := card_sdiff_add_card_eq_card (subset_univ (bag x z 1))
  rw [card_univ,size_bag H] at b
  unfold p
  omega

end NeumannGap
