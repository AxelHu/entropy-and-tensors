import ExteriorSieve.Incidence
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

/-- Count a union by giving each witness a set of codes of a uniform budget. -/
lemma cover {A I : Type} {B : I → Type} [Finite I] [∀ i, Finite (B i)]
    (C : A → Prop) (decode : ∀ i, B i → A) (L : ℕ)
    (le : ∀ i, Nat.card (B i) ≤ L)
    (h : ∀ a, C a → ∃ i, ∃ b, decode i b = a) :
    Nat.card {a // C a} ≤ Nat.card I * L := by
  letI := Fintype.ofFinite I
  choose i b hb using fun a : {a // C a} => h a a.property
  let code (a : {a // C a}) : Σ i, B i := ⟨i a,b a⟩
  have inj : Injective code := by
    intro x y e
    exact Subtype.ext ((hb x).symm.trans ((congrArg (Sigma.uncurry decode) e).trans (hb y)))
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_sigma,Nat.card_eq_fintype_card]
  simpa using sum_le_sum (s := univ) (fun i _ => le i)

lemma card_fibres {I : Type} [Finite I] (B : I → Type) [∀ i, Finite (B i)] (L : ℕ)
    (le : ∀ i, Nat.card (B i) ≤ L) : Nat.card (Σ i, B i) ≤ Nat.card I * L := by
  letI := Fintype.ofFinite I
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  simpa using sum_le_sum (s := univ) (fun i _ => le i)

lemma subspace_card [FiniteDimensional K W] [Finite K] (L : Submodule K W)
    {s : ℕ} (h : finrank K L + s ≤ finrank K W) :
    Nat.card L * Nat.card K ^ s ≤ Nat.card W := by
  rw [Module.natCard_eq_pow_finrank (K := K),
      Module.natCard_eq_pow_finrank (V := W) (K := K),←pow_add]
  exact Nat.pow_le_pow_right Nat.card_pos h

lemma comap_card [FiniteDimensional K W] [FiniteDimensional K V] [Finite K]
    (D : W →ₗ[K] V) (L : Submodule K V)
    {s : ℕ} (h : finrank K L + s ≤ finrank K D.range) :
    Nat.card (L.comap D) * Nat.card K ^ s ≤ Nat.card W := by
  let u : L.comap D →ₗ[K] L := (D.comp (L.comap D).subtype).codRestrict L
    (fun x => x.property)
  let v : u.ker →ₗ[K] D.ker :=
    ((L.comap D).subtype.comp u.ker.subtype).codRestrict _ (fun x =>
      congrArg Subtype.val (LinearMap.mem_ker.mp x.property))
  have neu : finrank K u.ker ≤ finrank K D.ker :=
    LinearMap.finrank_le_finrank_of_injective (f := v) (by
      intro x y e; exact Subtype.ext (Subtype.ext (congrArg (fun t : D.ker => t.val) e)))
  apply subspace_card
  have h₀ := u.finrank_range_add_finrank_ker
  have h₁ := D.finrank_range_add_finrank_ker
  have h₂ := u.range.finrank_le
  omega

/-- Splitting a tuple by its head, with a cheap class of heads and a class
spending one of a bounded number of exceptional steps. -/
lemma split_card {A : Type} [Finite A] {n c d : ℕ}
    (C : (Fin (n+1) → A) → Prop) (P : A → Prop) (T : (Fin n → A) → Prop)
    (F : A → (Fin n → A) → Prop)
    (h : ∀ x, C x → (P (x 0) → T (fun i => x i.succ)) ∧
       (¬P (x 0) → F (x 0) (fun i => x i.succ)))
    (hs : Nat.card {y // T y} ≤ c)
    (hh : ∀ z, ¬ P z → Nat.card {y // F z y} ≤ d) :
    Nat.card {x // C x} ≤ Nat.card {a // P a} * c + Nat.card A * d := by
  let L := {a // P a} × {y // T y}
  let R := Σ z : {a // ¬P a}, {y // F z y}
  let code : {x // C x} → L ⊕ R := fun x =>
    if hp : P (x.val 0) then
      .inl (⟨_,hp⟩,⟨_,(h x x.property).1 hp⟩)
    else
      .inr ⟨⟨_,hp⟩,⟨_,(h x x.property).2 hp⟩⟩
  let decode : L ⊕ R → (Fin (n+1) → A) :=
    Sum.elim (fun l => Matrix.vecCons l.1.val l.2.val)
      (fun r => Matrix.vecCons r.1.val r.2.val)
  have e (x : {x // C x}) : decode (code x) = x.val := by
    unfold code
    split <;> exact cons_tail _
  have inj : Injective code :=
    fun x y hxy => Subtype.ext ((e x).symm.trans ((congrArg decode hxy).trans (e y)))
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_sum]
  apply Nat.add_le_add
  · rw [show L = _ from rfl,Nat.card_prod]
    exact Nat.mul_le_mul_left _ hs
  · have w : Nat.card R ≤ Nat.card {a // ¬P a} * d :=
      card_fibres _ d (fun z => hh _ z.property)
    exact w.trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective
      (fun z : {a // ¬P a} => z.val) Subtype.val_injective))

end ExteriorSieve
end
