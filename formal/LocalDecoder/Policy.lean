import LocalDecoder.Factorial

/-! A single family of finite-index labels valid simultaneously for
all short tuples of its objects, all targets, and all admissible maps. -/
namespace LocalDecoder.Policy
open LayerPacking Submodule Function
open TwinFiltration TwinFiltration.Tensor
open SlidingPencil MixedSubstitution
open LayerCriterion BiasCompression
noncomputable section
universe w j v z
variable {S : Type z} {X : S → Type v} [∀ i, AddCommGroup (X i)]
  {p u n : ℕ} {U : ∀ i, Submodule ℤ (X i)}
  {q : S → ℕ} {c : S → ℝ}

theorem reusable (hu : 0 < u)
    (U : ∀ i, Submodule ℤ (X i)) (q : S → ℕ) [∀ i, Finite (X i ⧸ U i)]
    (c : ∀ i, vol (X i ⧸ U i) ≤ (2:ℝ)^(q i)*Real.log 2) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, Finite (X i ⧸ K i)) ∧
      (∀ i, vol (X i ⧸ K i) ≤ cost u (q i) * vol (X i ⧸ U i)) ∧
      ∀ {ι : Type j} [Fintype ι] (g : ι → S), Fintype.card ι ≤ 2*u →
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ (fun i => X (g i)) W),
        Vanishes T (fun i => U (g i)) →
        T ∈ Slices W (fun i => (K (g i)).mkQ) := by
  have base (i) : Sized (U i) (vol (X i ⧸ U i)) := Sized.of_finite le_rfl
  obtain ⟨K,ku,ck,e⟩ := portfolio.{w,j} hu base c
  letI f : ∀ i, Finite (X i ⧸ K i) := fun i => Sized.finite (ck i)
  refine ⟨K,ku,f,fun i => Sized.bound (ck i),?_⟩
  intro ι _ g hk W _ T hz
  letI : ∀ i, Module.Finite ℤ (X i ⧸ K i) := fun i => Module.Finite.of_finite
  letI : ∀ i, Module.FinitePresentation ℤ (X i ⧸ K i) := fun i =>
    Module.finitePresentation_of_finite ℤ _
  apply (arithmetical_layer_criterion arithmetic_int _ (fun i => (K (g i)).mkQ_surjective) T).mp
  intro a x hx
  exact (absolute a _).mpr (e g hk T hz _ x (fun i => (qtest _).mp ((absolute a _).mp (hx i))))

#print axioms reusable

end
end LocalDecoder.Policy
