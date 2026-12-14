import TwinFiltration.Extension

/-! Quasilinear enlargement of a zero box for every finite arity.
The labels are common to the full class of maps annihilating the
given box, even as the target changes. Logarithms are natural. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
universe w v j
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  {W : Type w} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution
open LayerCriterion BiasCompression

theorem all_forms (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    (U : ∀ i, Submodule ℤ (X i)) (q : ι → ℕ) [∀ i, Finite (X i ⧸ U i)]
    (c : ∀ i, vol (X i ⧸ U i) ≤ (2:ℝ)^(q i)*Real.log 2) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, Finite (X i ⧸ K i)) ∧
      (∀ i, vol (X i ⧸ K i) ≤ cost u (q i) * vol (X i ⧸ U i)) ∧
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W), Vanishes T U →
        T ∈ Slices W (fun i => (K i).mkQ) := by
  have base (i) : Sized (U i) (vol (X i ⧸ U i)) := Sized.of_finite le_rfl
  obtain ⟨K,ku,ck,e⟩ := extend.{w} hu hk base c
  letI f : ∀ i, Finite (X i ⧸ K i) := fun i => Sized.finite (ck i)
  refine ⟨K,ku,f,fun i => Sized.bound (ck i),?_⟩
  intro W _ T hz
  letI : ∀ i, Module.Finite ℤ (X i ⧸ K i) := fun i => Module.Finite.of_finite
  letI : ∀ i, Module.FinitePresentation ℤ (X i ⧸ K i) := fun i =>
    Module.finitePresentation_of_finite ℤ _
  apply (arithmetical_layer_criterion arithmetic_int _ (fun i => (K i).mkQ_surjective) T).mp
  intro a x hx
  exact (absolute a _).mpr (e T hz _ x (fun i => (qtest _).mp ((absolute a _).mp (hx i))))

#print axioms all_forms

end
end TwinFiltration.Tensor
