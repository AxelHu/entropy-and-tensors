import AnalyticThickness

/-!
Two estimates behind the analytic argument. The statements use only
Mathlib data. They do not assert analytic continuation or the fractal
covering result.
-/
namespace ScaleEstimates
open Finset MeasureTheory

/-- Weighted norm of an averaged Newton interpolant. -/
theorem stieltjes (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : ∀ᵐ u ∂μ, 0 ≤ u)
    (t : ℕ → ℂ) (h : ℕ) (ht : ∀ i < h, 0 < (t i).re ∧ ‖t i‖ ≤ 1)
    (ζ ε : ℝ) (hz : 0 ≤ ζ) (he : 0 ≤ ε)
    (hε : ∀ i < h, ζ ≤ ε * ‖t i‖) (fit : (1+ε)^h ≤ 2) :
    ∃ d : ℝ → ℕ → ℂ,
      (∀ u : ℝ, d u 0 = ((1:ℂ)+u)*t 0/((u:ℂ)+t 0)) ∧
      (∀ (u : ℝ) (j : ℕ), d u (j+1) =
        (-1:ℂ)^j * (1+u)*u / ∏ i ∈ range (j+2), ((u:ℂ)+t i)) ∧
      (∀ j < h, Integrable (fun u => d u j) μ) ∧
      (∀ u : ℝ, 0 ≤ u → 0 < h → ∃ c : ℂ, ∀ z : ℂ,
        ((u:ℂ)+z) * (∑ j ∈ range h, d u j * ∏ i ∈ range j, (z - t i)) =
        (1+u)*z + c * (∏ i ∈ range h, (z - t i))) ∧
      ∃ p : ℕ → ℂ, (∑ n ∈ range h, ‖p n‖ * ζ^n) ≤ 4 * h ∧
        ∀ z : ℂ, (∑ n ∈ range h, p n * z^n) =
          ∑ j ∈ range h, (∫ u, d u j ∂μ) * ∏ i ∈ range j, (z - t i) := by
  refine ⟨AnalyticThickness.Newton.coef t,fun _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · exact fun j hj => AnalyticThickness.Newton.coef_integrable hu (fun i hi => ht i (by omega))
  · intro u pos hh
    cases h with
    | zero => omega
    | succ k =>
      exact ⟨AnalyticThickness.Newton.err t u k,
        AnalyticThickness.Newton.kernel_polynomial pos ht⟩
  · exact ⟨_, AnalyticThickness.Newton.interpolation_bound hu ht hz he hε fit,
      fun z => AnalyticThickness.Newton.representation _ _ z h⟩

/-- Cost and first visible scale of a jet history, indexed from order j₀. -/
theorem visibility (a b H Q : ℝ) (j₀ N : ℕ) (u : ℕ → ℝ) (d : ℕ → ℕ → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hH : 2*b ≤ H) (hQ : 0 ≤ Q) (hj : 0 < j₀)
    (ju : ∀ t < N, a ≤ u t)
    (jd : ∀ j t, 0 ≤ d j t)
    (init : d 0 0 ≤ Q)
    (mono : ∀ t, Antitone (fun j => d j t))
    (step : ∀ j t, t < N → d j (t+1) - d j t ≤ b * (j₀+j:ℝ) - u t)
    (fast : ∀ (j t : ℕ), t < N → H*(j₀+j:ℝ)^2 ≤ d j t → a*(j₀+j:ℝ) ≤ u t)
    (L m : ℕ) (hL : 3 ≤ L) (ratio : 4*b ≤ a*L) :
    let j := j₀ * L^(2*m)
    let C := 2*b*L/a
    let κ := C / (C+1/2)
    let B := κ^m * (b*j₀*N) + 4*Q
    0 ≤ κ ∧ κ < 1 ∧
    (∑ t ∈ range N, if H*(j:ℝ)^2 ≤ d (j-j₀) t then u t else 0) ≤ B ∧
    ∀ T : ℝ, 0 ≤ T → T + H*(j:ℝ)^2 + b*j + B < ∑ t ∈ range N, u t →
      ∃ t < N, d (j-j₀) t < H*(j:ℝ)^2 ∧ T ≤ ∑ i ∈ range t, u i ∧
        (∑ i ∈ range t, u i) ≤ T + H*(j:ℝ)^2 + b*j + B := by
  exact AnalyticThickness.History.estimates (N := N)
    ⟨a,b,H,Q,j₀,u,d,ha,hb,hH,hQ,hj,ju,jd,init,mono,step,fast⟩ L m hL ratio

#print axioms stieltjes
#print axioms visibility
end ScaleEstimates
