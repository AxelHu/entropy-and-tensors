import CountableCorner.Cyclic
import CountableCorner.Countable

/-! A direct sum of cyclics on a component supplies the coordinate atlas. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

variable {A X : Type u} [AddCommGroup A] [Module R A] [AddCommGroup X] [Module R X]

structure Chart (e : R) (v : ℕ → A) : Prop where
  supported : ∀ j, e • v j = v j
  covers : ∀ x : A, e • x ∈ span R (Set.range v)
  separates : ∀ c : Seq R, Finsupp.linearCombination R v c = 0 → ∀ i, c i • v i = 0

lemma combo_map {f : X →ₗ[R] A} {v : ℕ → X} (c : Seq R) :
    f (Finsupp.linearCombination R v c) = Finsupp.linearCombination R (f ∘ v) c := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,Function.comp_apply]

lemma Chart.atlas {v : ℕ → A} (h : Chart e v)
    (k : ∀ j l, ∃ t : R, (∀ r : R, r • v l = 0 → (r*t) • v j = 0) ∧
      (∀ r : R, r • v j = 0 → (r*(1-t)) • v l = 0))
    {f : X →ₗ[R] A} (sf : Function.Surjective f) : Nonempty (Atlas (e • f)) := by
  choose w hw using fun i => sf (v i)
  choose t a b using k
  have l (i : ℕ) : (e • f) (w i) = v i := by rw [LinearMap.smul_apply,hw,h.supported]
  have q : (e • f) ∘ w = v := funext l
  refine ⟨⟨w,⟨?_,?_⟩,t,?_,?_⟩⟩
  · intro x
    have r := h.covers (f x)
    rw [←Finsupp.range_linearCombination] at r
    obtain ⟨c,hc⟩ := r
    exact ⟨c,by rw [combo_map,q];exact hc⟩
  · intro c hc i
    rw [combo_map,q] at hc
    rw [l];exact h.separates c hc i
  · intro j i r hr
    rw [l] at hr
    rw [l];exact a j i r hr
  intro j i r hr
  rw [l] at hr
  rw [l];exact b j i r hr

end
end CountableCorner
