import WordSpectrum.Nest

/-! Separate multiplicativity factors through abelianization in all slots at once. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {n : ℕ} {G A : Type} [Group G] [AddCommGroup A]

def Separate (f : (Fin n → G) → A) : Prop :=
  ∀ i x y z, f (input i x (y*z)) = f (input i x y) + f (input i x z)

abbrev ab (x : G) : Additive (Abelianization G) := Additive.ofMul (Abelianization.of x)

lemma ab_surj : Function.Surjective (ab : G → Additive (Abelianization G)) := by
  intro a
  exact QuotientGroup.mk_surjective (s:=commutator G) a.toMul

lemma ab_mul (x y : G) : ab (x*y) = ab x + ab y :=
  congrArg Additive.ofMul (map_mul Abelianization.of x y)

variable {f : (Fin n → G) → A}

lemma Separate.slot (hf : Separate f) (i : Fin n) (x y z : Fin n → G)
    (h : ab (y i) = ab (z i)) : f (input i x y) = f (input i x z) := by
  let g : G →* Multiplicative A := MonoidHom.mk'
    (fun a => Multiplicative.ofAdd (f (input i x (fun _ => a))))
    (fun a b => congrArg Multiplicative.ofAdd (hf i x (fun _ => a) (fun _ => b)))
  have he (v : Fin n → G) : g (v i) = Multiplicative.ofAdd (f (input i x v)) := by
    have e : input i x (fun _ => v i) = input i x v := by
      funext j;by_cases hij : i=j
      · subst j;rfl
      simp [input,hij]
    change Multiplicative.ofAdd (f _) = _
    rw [e]
  have ha : Abelianization.of (y i) = Abelianization.of (z i) := h
  have e := congrArg (Abelianization.lift g) ha
  rw [Abelianization.lift_apply_of,Abelianization.lift_apply_of,he,he] at e
  exact congrArg Multiplicative.toAdd e

lemma Separate.factor (hf : Separate f) (x y : Fin n → G)
    (h : ∀ i, ab (x i) = ab (y i)) : f x = f y := by
  let changeAt := fun (s : Finset (Fin n)) (i : Fin n) => if i ∈ s then y i else x i
  have he (s : Finset (Fin n)) : f x = f (changeAt s) := by
    induction s using Finset.induction_on with
    | empty => simp [changeAt]
    | @insert i s hi ih =>
      have h₁ : input i (changeAt s) x = changeAt s := by
        funext j;by_cases hij : i = j
        · subst j;simp [input,changeAt,hi]
        simp [input,hij]
      have h₂ : input i (changeAt s) y = changeAt (insert i s) := by
        funext j;by_cases hij : i = j
        · subst j;simp [input,changeAt]
        simp [input,changeAt,hij,Ne.symm hij]
      exact ih.trans (by rw [←h₁,←h₂];exact hf.slot i _ _ _ (h i))
  simpa [changeAt] using he Finset.univ

end WordSpectrum
