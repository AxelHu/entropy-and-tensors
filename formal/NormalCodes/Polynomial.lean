import NormalCodes.Patterns

/-!
# A polynomial bijection to the Sylow sets

A group polynomial is a word with constants. The forward coordinates
and the inverse on the product of the chosen Sylow sets are all such
words. Consequently the same coordinates split every reflexive subpower,
of arbitrary arity.
-/
namespace NormalCodes
open Subgroup
variable {G : Type*} [Group G]

def words {D : Type*} (input : Set (D → G)) : Subgroup (D → G) :=
  closure {f | f ∈ input ∨ ∃ g, f = fun _ => g}

theorem reflexive_words {D : Type*} (input : Set (D → G)) : Reflexive (words input) :=
  fun g => subset_closure (Or.inr ⟨g,rfl⟩)

theorem apply_words {D I : Type*} {R : Subgroup (I → G)} (hr : Reflexive R)
    {input : Set (D → G)} (x : I → D) (hx : ∀ f ∈ input, f ∘ x ∈ R)
    {f : D → G} (h : f ∈ words input) : f ∘ x ∈ R := by
  induction h using closure_induction with
  | mem f hf =>
    rcases hf with he|⟨g,rfl⟩
    · exact hx f he
    · exact hr g
  | one => exact R.one_mem
  | mul a b _ _ ha hb => exact R.mul_mem ha hb
  | inv a _ ha => exact R.inv_mem ha

variable (P : ∀ p : Primes G, Sylow p.val G)
abbrev Digits := ∀ p, (P p).toSubgroup
def readDigit (p : Primes G) (x : Digits P) : G := x p

variable [Finite G]

theorem digits_card : Nat.card (Digits P) = Nat.card G := by
  apply size (p := Subtype.val) P (fun i => Nat.prime_of_mem_primeFactors i.property)
    Subtype.val_injective
  exact fun q hq => Finset.mem_image.mpr ⟨⟨q,hq⟩,Finset.mem_univ _,rfl⟩

theorem Reflexive.inverse {I : Type*} [Finite I] {R : Subgroup (I → G)} (hr : Reflexive R)
    (e : G ≃ Digits P) (he : ∀ p, readDigit P p ∘ e ∈ words {id})
    (x : I → G) (hx : ∀ p, readDigit P p ∘ e ∘ x ∈ R) : x ∈ R := by
  have inside (y : R) (p) : readDigit P p ∘ e ∘ y.val ∈ R := by
    apply apply_words hr y.val _ (he p)
    rintro f rfl
    exact y.property
  let send (y : R) : Samples R P := fun p => ⟨⟨_,inside y p⟩,fun i => (e (y.val i) p).property⟩
  have inj : Function.Injective send := by
    intro y z h
    apply Subtype.ext
    funext i
    apply e.injective
    funext p
    apply Subtype.ext
    exact congrArg (fun w : Samples R P => (w p).val.val i) h
  have bij := (Nat.bijective_iff_injective_and_card send).mpr ⟨inj,(hr.size P).symm⟩
  obtain ⟨y,hy⟩ := bij.2 (fun p => ⟨⟨_,hx p⟩,fun i => (e (x i) p).property⟩)
  have hyx : y.val = x := by
    funext i
    apply e.injective
    funext p
    apply Subtype.ext
    exact congrArg (fun w : Samples R P => (w p).val.val i) hy
  exact hyx ▸ y.property

/-- Each coordinate of the bijection is polynomial, and its inverse
is the restriction of a polynomial in the primary coordinates. -/
theorem polynomial : ∃ e : G ≃ Digits P,
    (∀ p, readDigit P p ∘ e ∈ words {id}) ∧
    (⇑e.symm ∈ words (Set.range (readDigit P))) := by
  have hr := reflexive_words ({id} : Set (G → G))
  have hi : (id : G → G) ∈ words {id} := subset_closure (Or.inl rfl)
  obtain ⟨z,hz⟩ := hr.pattern P ⟨id,hi⟩
  have hin : Function.Injective (sampleAt P z) := fun _ _ h => (hz _ _).mp h
  let e := Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hin,(digits_card P).symm⟩)
  have he (p) : readDigit P p ∘ e ∈ words {id} := (z p).val.property
  refine ⟨e,he,?_⟩
  apply (reflexive_words (Set.range (readDigit P))).inverse P e he
  intro p
  rw [Equiv.self_comp_symm,Function.comp_id]
  exact subset_closure (Or.inl ⟨p,rfl⟩)

/-- No arity bound is needed. The same equivalence works for all
reflexive subgroups of powers at once. -/
theorem all_reflexive : ∃ e : G ≃ Digits P,
    ∀ {I : Type*} {R : Subgroup (I → G)}, Reflexive R →
      ∀ x : I → G, x ∈ R ↔ ∀ p, readDigit P p ∘ e ∘ x ∈ R := by
  obtain ⟨e,he,hi⟩ := polynomial P
  refine ⟨e,fun hr x => ⟨fun hx p => ?_,fun h => ?_⟩⟩
  · apply apply_words hr x _ (he p)
    rintro f rfl
    exact hx
  · have hh := apply_words hr (e ∘ x) (by
      rintro _ ⟨p,rfl⟩
      exact h p) hi
    simpa [← Function.comp_assoc] using hh

end NormalCodes
