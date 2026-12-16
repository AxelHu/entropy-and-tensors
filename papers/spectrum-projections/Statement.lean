import SlopeClouds

/-!
Independent statement. No local predicate or construction occurs in the
statement; the final proof uses the theorem exported from SlopeClouds.
-/

noncomputable section
namespace ProjectionStatement
open Metric Filter Topology MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def axis (v : ℝ) : Plane :=
  !₂[1 / Real.sqrt (1+v^2),v / Real.sqrt (1+v^2)]

def direction (v : ℝ) (x : Plane) : ℝ := (x 0 + v * x 1) / Real.sqrt (1+v^2)

theorem orthogonal_projection (v : ℝ) :
    ‖axis v‖ = 1 ∧ ∀ x : Plane, direction v x = inner ℝ x (axis v) :=
  ⟨SlopeClouds.axis_unit v,SlopeClouds.direction_axis v⟩

def N (Y : Set ℝ) (r : ℝ) : ℕ := (Metric.externalCoveringNumber r.toNNReal Y).toNat

def admission (Y : Set ℝ) (a : ℝ → ℝ → Prop) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1 ∧
  ∀ z ∈ Y, ∀ R r : ℝ, 0 < r → r ≤ R → a R r → R < ρ →
    (N (Y ∩ closedBall z R) r : ℝ) ≤ C * (R/r)^s

def price (Y : Set ℝ) (a : ℝ → ℝ → Prop) := sInf {s | admission Y a s}
def spectrum (Y : Set ℝ) (θ : ℝ) := price Y (fun R r => r = R^(1/θ))
def gap (Y : Set ℝ) (δ : ℝ) := price Y (fun R r => r ≤ R^(1+δ))
def quasi (Y : Set ℝ) := sSup {s | ∃ δ : ℝ, 0 < δ ∧ gap Y δ = s}

def lower (θ : ℝ) : ℝ := min 1 ((1+θ/(6*(1-θ)))/2)

theorem projection_failure :
    ∃ X : Set Plane, X.Nonempty ∧ IsCompact X ∧
      (∀ x ∈ X, ∀ y ∈ X, |x 0-y 0| ≤ 2*|x 1-y 1|) ∧
      (∀ v : ℝ, Tendsto (gap (direction v '' X)) (𝓝[>] 0) (𝓝 (quasi (direction v '' X)))) ∧
      (∀ v ∈ Set.Ioo (0:ℝ) 1, quasi (direction v '' X) = 1 ∧
        ∀ θ ∈ Set.Ioo (0:ℝ) 1, lower θ ≤ spectrum (direction v '' X) θ ∧
          1/2 < spectrum (direction v '' X) θ ∧ (6/7 ≤ θ → spectrum (direction v '' X) θ = 1)) ∧
      (∀ v : ℝ, 4 ≤ v → quasi (direction v '' X) = 1/2 ∧
        ∀ θ ∈ Set.Ioo (0:ℝ) 1, spectrum (direction v '' X) θ = 1/2) ∧
      (∀ θ ∈ Set.Ioo (0:ℝ) 1, ¬ ∃ s : ℝ, ∀ᵐ v ∂volume, spectrum (direction v '' X) θ = s) ∧
      (¬ ∃ s : ℝ, ∀ᵐ v ∂volume, quasi (direction v '' X) = s) ∧
      (∀ μ : Measure ℝ, 0 < μ (Set.Ioo 0 1) → 0 < μ (Set.Ioo 4 5) →
        (∀ θ ∈ Set.Ioo (0:ℝ) 1, ¬ ∃ s : ℝ, ∀ᵐ v ∂μ, spectrum (direction v '' X) θ = s) ∧
        (¬ ∃ s : ℝ, ∀ᵐ v ∂μ, quasi (direction v '' X) = s)) :=
  SlopeClouds.projection_failure

#print axioms orthogonal_projection
#print axioms projection_failure

end ProjectionStatement
