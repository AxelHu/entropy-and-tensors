import PolynomialSpectrum.Strong

/-! Uniform inversion over arbitrary finite abelian inputs, with a fixed cyclic alphabet. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {N d : ℕ} [NeZero N] {J X : Type} [Fintype J] [AddCommGroup X]

def factorThrough (d k : ℕ) (P : X → ZMod N) : Prop :=
  ∃ (Q : X → Fin k → ZMod N) (θ : (Fin k → ZMod N) → ZMod N),
    Poly d Q ∧ ∀ x, P x = θ (Q x)

omit [NeZero N] in
lemma pad {k : ℕ} {P : X → ZMod N} {Q : X → J → ZMod N}
    {θ : (J → ZMod N) → ZMod N} (hQ : Poly d Q)
    (he : ∀ x, P x = θ (Q x)) (hk : Fintype.card J ≤ k) : factorThrough d k P := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin k) by simpa)
  let Q' (x : X) := Function.extend e (Q x) (fun _ => 0)
  refine ⟨Q',fun v => θ (v ∘ e),?_,?_⟩
  · apply poly_pi.mpr
    intro i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      simp only [Q',e.injective.extend_apply]
      exact poly_pi.mp hQ j
    simp only [Q',Function.extend_apply' _ _ _ h]
    exact poly_const _ _
  · intro x
    rw [he]
    exact congrArg θ (funext fun j => (e.injective.extend_apply (Q x) (fun _ => 0) j).symm)

theorem uniform (N d : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ (X : Alphabet) (P : X.obj → ZMod N), Poly (d+1) P →
      δ ≤ bias ZMod.stdAddChar P → factorThrough d k P := by
  by_contra! hn
  choose X P hp hb hs using hn
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have h : ¬ Tendsto (fun n => bias ZMod.stdAddChar (P n)) u (𝓝 0) := by
    intro he
    obtain ⟨n,h⟩ := (he.eventually_lt_const hδ).exists
    exact h.not_ge (hb n)
  obtain ⟨J,t,Q,θ,hQ,he⟩ := strong N d u (X:=fun n => (X n).obj)
    (fun _ => 0) P (fun n => (hp n).good) h
  obtain ⟨n,hn,hle⟩ := (he.and ((eventually_ge_atTop (Fintype.card J)).filter_mono
    (Ultrafilter.of_le _))).exists
  exact hs n (pad (hQ n).poly hn hle)

theorem inverse (N d : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ (X : Type) [AddCommGroup X] [Fintype X] (P : X → ZMod N),
      Poly (d+1) P → δ ≤ bias ZMod.stdAddChar P →
      ∃ (Q : X → Fin k → ZMod N) (θ : (Fin k → ZMod N) → ZMod N),
        Poly d Q ∧ ∀ x, P x = θ (Q x) := by
  obtain ⟨k,hk⟩ := uniform N d hδ
  exact ⟨k,fun X _ _ P hp hb => hk {obj:=X} P hp hb⟩

#print axioms inverse

end PolynomialSpectrum
