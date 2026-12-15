import FactorialThreshold.PairTag

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable [Finite K] [FiniteDimensional K W]

lemma coset_bound {D : Submodule K V} {E : Finset V}
    (h : ∀ x ∈ E, ∀ y ∈ E, x-y ∈ D) :
    E.card ≤ Nat.card K ^ finrank K D := by
  rcases E.eq_empty_or_nonempty with h0|⟨y,hy⟩
  · simp [h0]
  letI : Finite D := Module.finite_of_finite K
  let φ : E → D := fun u => ⟨u.val-y,h _ u.property y hy⟩
  have hi : Injective φ := by
    intro u v he
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
  have hh := Nat.card_le_card_of_injective φ hi
  rwa [Nat.card_eq_fintype_card,Fintype.card_coe,
    Module.natCard_eq_pow_finrank (K := K)] at hh

lemma affine_size {Z : Finset (V →ₗ[K] W)}
    (h : ∀ f ∈ Z, ∀ g ∈ Z, ∀ s : S, f s = g s) :
    Z.card ≤ Nat.card K ^ (cod S * finrank K W) := by
  rcases Z.eq_empty_or_nonempty with h0|⟨g,hg⟩
  · simp [h0]
  letI : Finite (V →ₗ[K] W) := Module.finite_of_finite K
  let φ : Z → {f : V →ₗ[K] W // S ≤ f.ker} := fun u =>
    ⟨u.val-g,fun x hx => sub_eq_zero.mpr (h _ u.property g hg ⟨x,hx⟩)⟩
  have hi : Injective φ := by
    intro u v he
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
  have hh := Nat.card_le_card_of_injective φ hi
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hh
  exact hh.trans (count_zero (W := W) S).le

lemma mult_code {I R : Type} (E : Finset I) {p : I → R} {a b : ℕ}
    (hb : (E.image p).card ≤ b)
    (ha : ∀ T : Finset I, T ⊆ E → (∀ x ∈ T, ∀ y ∈ T, p x = p y) → T.card ≤ a) :
    E.card ≤ a*b := by
  refine le_trans ?_ (Nat.mul_le_mul_left a hb)
  apply card_le_mul_card_image
  intro z _
  exact ha _ (filter_subset ..)
    (fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)


end FactorialThreshold
end
