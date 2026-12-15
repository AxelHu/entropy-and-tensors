import PlaneDiameter.Global

/-! Combine the exact numerical-certificate interface with the supremum over Borel laws. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

open MeasureTheory
open scoped ENNReal

def values (X : Set ℂ) : Set ℝ :=
  {v | ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x∈X) ∧ energy μ = v}

def price (X : Set ℂ) := sSup (values X)

lemma reference_bound : Global reuleaux 2 := by
  intro μ hi hm
  have h1 (a : ℂ) (ha : a ∈ reuleaux) : (∫ b, dist a b ∂μ) ≤ 2 := by
    have h : (fun b => dist a b) ≤ᵐ[μ] (fun _ => (2:ℝ)) := by
      filter_upwards [hm] with b hb
      linarith [ha 0,hb 0,dist_triangle_right a b (vertex 0)]
    simpa using integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun _ => dist_nonneg)) (integrable_const (2:ℝ)) h
  have h : (fun a => ∫ b, dist a b ∂μ) ≤ᵐ[μ] (fun _ => (2:ℝ)) :=
    hm.mono h1
  simpa [energy] using integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun _ => integral_nonneg fun _ => dist_nonneg))
    (integrable_const (2:ℝ)) h

lemma reference : Global reuleaux (price reuleaux) := by
  have hh : BddAbove (values reuleaux) := by
    refine ⟨2,?_⟩
    rintro _ ⟨ν,hν,hs,rfl⟩
    exact reference_bound ν hν hs
  exact fun μ hμ hm => le_csSup hh ⟨μ,hμ,hm,rfl⟩

lemma supremum_le {X : Set ℂ} {M : ℝ} (hn : X.Nonempty) (h : Global X M) :
    price X ≤ M := by
  obtain ⟨x,hx⟩ := hn
  apply csSup_le
  · have ha : ∀ᵐ z ∂Measure.dirac x, z∈X := by
      rw [ae_iff,Measure.dirac_apply,indicator_of_notMem (show x ∉ {z | z ∉ X} from not_not.mpr hx)]
    exact ⟨_,Measure.dirac x,by infer_instance,ha,rfl⟩
  · rintro _ ⟨ν,hν,hs,rfl⟩
    exact h ν hν hs

theorem maximum {X : Set ℂ} (ht : Tests) (hn : X.Nonempty)
    (hx : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) : price X ≤ price reuleaux :=
  supremum_le hn (global_diameter ht reference hx)

theorem discounted {X : Set ℂ} {r : ℝ} {c : ℂ}
    (ht : Tests) (hn : X.Nonempty) (hx : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hc : ∀ x∈X, dist c x ≤ r) (hr : 1/2 ≤ r) (hu : r ≤ 1/Real.sqrt 3) :
    price X ≤ price reuleaux - defect r/6000 ∧
    price reuleaux - defect r/6000 ≤ price reuleaux - 3/1000*(1/Real.sqrt 3 - r) := by
  have he := radius_deficit (angle_range hr hu)
  rw [circumference hr] at he
  exact ⟨supremum_le hn (global_angle ht reference hx hc),by linarith⟩
