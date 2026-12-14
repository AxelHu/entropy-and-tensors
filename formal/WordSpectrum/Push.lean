import WordSpectrum.Nest

/-! A surjective homomorphism preserves uniform laws, even from a nonabelian source. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G H A B : Type} [Group G] [AddGroup A] [AddCommGroup B] {n : ℕ}

def spread {X Y : Type} (n : ℕ) (π : X → Y) (x : Fin n → X) : Fin n → Y := π ∘ x

lemma spread_surj {X Y : Type} {π : X → Y} (hπ : Function.Surjective π) (n : ℕ) :
    Function.Surjective (spread n π) := by
  intro y
  choose x hx using fun i => hπ (y i)
  exact ⟨x,funext hx⟩

lemma spread_input {X Y : Type} (π : X → Y) (i : Fin n) (x y : Fin n → X) :
    spread n π (input i x y) = input i (spread n π x) (spread n π y) := by
  funext j;by_cases e : i=j <;> simp [spread,input,e]

lemma spread_mul {π : G → A} (h : ∀ a b, π (a*b) = π a + π b)
    (x y : Fin n → G) : spread n π (x*y) = spread n π x + spread n π y := by
  funext i;exact h _ _

variable [Fintype G] [Fintype A]

lemma translated_law {π : G → A} (hπ : Function.Surjective π)
    (h : ∀ a b, π (a*b) = π a + π b) (f : A → B) :
    law (f ∘ π) = law f := by
  funext χ
  have hl (a : A) : (𝔼 x, χ (f (a + π x))) = 𝔼 x, χ (f (π x)) := by
    obtain ⟨g,rfl⟩ := hπ a
    apply Fintype.expect_equiv (Equiv.mulLeft g)
    intro x;rw [←h];rfl
  have hr (x : G) : (𝔼 a, χ (f (a + π x))) = 𝔼 a, χ (f a) :=
    Fintype.expect_equiv (Equiv.addRight (π x)) _ _ (fun _ => rfl)
  have he : (𝔼 a, 𝔼 x, χ (f (a + π x))) = 𝔼 x, 𝔼 a, χ (f (a + π x)) :=
    Finset.expect_comm _ _ _
  simp only [hl,hr,Fintype.expect_const] at he
  exact he

lemma spread_law {π : G → A} (hπ : Function.Surjective π)
    (h : ∀ a b, π (a*b) = π a + π b) (f : (Fin n → A) → B) :
    law (f ∘ spread n π) = law f :=
  translated_law (spread_surj hπ n) (spread_mul h) f

end WordSpectrum
