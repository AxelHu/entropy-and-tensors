import PlaneDiameter

/-! A separate statement using Euclidean distances and probability measures.
The only project-specific hypothesis is the finite table certificate.
See Tables.lean and Table.lean for its exact specification. -/

noncomputable section
open Set MeasureTheory
open scoped Real
namespace CheckPlaneDiameter

def ray (a : ℝ) := Complex.exp ((a:ℂ)*Complex.I)

def triangle : Set ℂ :=
  {z | ∀ j : Fin 3,
    dist z (-(↑(1 / Real.sqrt 3 : ℝ) * ray (2*π*(j.val:ℝ)/3))) ≤ 1}

def optimum (X : Set ℂ) : ℝ := sSup
  {v | ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ X) ∧
    (∫ x, ∫ y, dist x y ∂μ ∂μ) = v}

def width (X : Set ℂ) :=
  ∀ a : ℝ, ∃ x∈X, ∃ y∈X, (ray a * (x-y)).re = 1

theorem example_body :
    IsCompact triangle ∧ Convex ℝ triangle ∧ width triangle ∧
    (∀ x∈triangle, ∀ y∈triangle, dist x y ≤ 1) :=
  PlaneDiameter.roundness

theorem maximum (numerical : PlaneDiameter.Tables) (X : Set ℂ) (hn : X.Nonempty)
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) : optimum X ≤ optimum triangle :=
  PlaneDiameter.maximum numerical.tests hn h

theorem stability (numerical : PlaneDiameter.Tables) (X : Set ℂ)
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hd : ∃ x∈X, ∃ y∈X, dist x y = 1) :
    ∃ (c : ℂ) (r : ℝ),
      ((∀ x∈X, dist c x ≤ r) ∧ ∀ d : ℂ, ∀ s : ℝ, (∀ x∈X, dist d x ≤ s) → r ≤ s) ∧
      (1/2 ≤ r ∧ r ≤ 1/Real.sqrt 3) ∧
      optimum X ≤ optimum triangle - (π - 6 * Real.arccos (1/(2*r)))/6000 ∧
      optimum triangle - (π - 6 * Real.arccos (1/(2*r)))/6000 ≤
        optimum triangle - 3/1000*(1/Real.sqrt 3 - r) :=
  PlaneDiameter.main numerical.tests h hd

theorem unique (numerical : PlaneDiameter.Tables) (X : Set ℂ)
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hw : width X)
    (hc : IsCompact X) (hv : Convex ℝ X) (he : optimum X = optimum triangle) :
    ∃ c : ℂ, ∃ a : ℝ, (fun x => ray a * (x-c)) '' X = triangle :=
  PlaneDiameter.unique numerical.tests h hw hc hv he

#print axioms example_body
#print axioms maximum
#print axioms stability
#print axioms unique
