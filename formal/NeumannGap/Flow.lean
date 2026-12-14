import NeumannGap.Gap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Weighted transport between the two coordinate sets of a translate graph. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

variable [Nonempty J] [Nonempty K]

omit [Fintype G] [Nonempty K] in
private lemma rows (H : UniqueTriple x y z) (S : Finset G) (f : G → ℕ) :
    card J * (∑ g ∈ S, ∑ w ∈ bag x z g, f w) =
      ∑ _ : J, ∑ k : K, ∑ g ∈ S, ∑ i : I, f ((x i)⁻¹ * (z k * g)) := by
  rw [sum_const, card_univ, Nat.nsmul_eq_mul, sum_comm]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [bag, sum_image (pairs H g).injOn, Fintype.sum_prod_type_right]

omit [Fintype G] in
lemma flow (H : UniqueTriple x y z) (S T : Finset G) (f : G → ℕ)
    (step : ∀ ⦃g⦄, g ∈ S → ∀ (j : J) (k : K), (y j)⁻¹ * (z k * g) ∈ T) :
    card J * (∑ g ∈ S, ∑ w ∈ bag x z g, f w) ≤
    card K * (∑ h ∈ T, ∑ w ∈ bag x y h, f w) := by
  rw [rows H, rows (flip H), sum_comm (s := (univ : Finset K)) (t := (univ : Finset J))]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro k _
  let m := fun g => (y j)⁻¹ * (z k * g)
  have sub : S.image m ⊆ T := by
    intro h hh
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hh
    exact step hg j k
  apply le_trans _ (sum_le_sum_of_subset sub)
  have inj : Function.Injective m :=
    fun _ _ e => mul_left_cancel (mul_left_cancel e)
  rw [sum_image inj.injOn]
  simp only [m, mul_inv_cancel_left, le_refl]

omit [Fintype G] in
private lemma transfer [Nonempty I] (H : UniqueTriple x y z) (S T : Finset G) (f : G → ℕ)
    (step : ∀ ⦃g⦄, g ∈ S → ∀ (j : J) (k : K), (y j)⁻¹ * (z k * g) ∈ T)
    (u v : ℕ) (low : ∀ g ∈ S, card I * u ≤ ∑ w ∈ bag x z g, f w)
    (high : ∀ h ∈ T, (∑ w ∈ bag x y h, f w) ≤ card I * v) :
    card J * u * S.card ≤ card K * v * T.card := by
  have h₁ := Nat.mul_le_mul_left (card J) (sum_le_sum low)
  have h₂ := Nat.mul_le_mul_left (card K) (sum_le_sum high)
  have h := h₁.trans ((flow H S T f step).trans h₂)
  rw [sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at h
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I))
  convert h using 1 <;> ring

lemma forward [Nonempty I] (H : UniqueTriple x y z) (i : ℕ) :
    card J * (card K - i) * (M x z i).card ≤
      card K * (i+1) * (N x y z (i+1)).card := by
  refine transfer H _ _ (fun w => if w ∈ bag x z 1 then 1 else 0) ?_ _ _ ?_ ?_
  · intro g hg j k
    rw [mem_N, Nat.mul_succ]
    exact (outward H (g := g) (j := j) (k := k) (by group)).trans
      (Nat.add_le_add_right (mem_M.mp hg) _)
  · intro g hg
    rw [← card_filter, filter_mem_eq_inter, Nat.mul_sub]
    have e := card_sdiff_add_card_inter (bag x z g) (bag x z 1)
    rw [size_bag H] at e
    rw [mem_M, p] at hg
    omega
  · intro h hh
    rw [← card_filter, filter_mem_eq_inter]
    exact mem_N.mp hh

lemma backward [Nonempty I] (H : UniqueTriple x y z)
    (close : card G < card I * card J + card I * card K) (i : ℕ) :
    card K * (card J - i) * (N x y z i).card ≤
      card J * (i+1) * (M x z (i+1)).card := by
  refine transfer (flip H) _ _ (fun w => if w ∉ bag x z 1 then 1 else 0) ?_ _ _ ?_ ?_
  · intro h hh k j
    rw [mem_M, Nat.mul_succ]
    exact (inward H close (h := h) (j := j) (k := k) (by group)).le.trans
      (Nat.add_le_add_right (mem_N.mp hh) _)
  · intro h hh
    rw [← card_filter, filter_notMem_eq_sdiff, Nat.mul_sub]
    have e := card_sdiff_add_card_inter (bag x y h) (bag x z 1)
    rw [size_bag (flip H)] at e
    rw [mem_N, q] at hh
    omega
  · intro g hg
    rw [← card_filter, filter_notMem_eq_sdiff]
    exact mem_M.mp hg

end NeumannGap
