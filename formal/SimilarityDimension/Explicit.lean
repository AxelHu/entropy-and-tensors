import SimilarityDimension.QuotientEntropy

/-! Statement in the language of finite Bernoulli words, affine similarities and standard dimensions. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Filter Topology

theorem similarity_dimension_explicit
    {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : A → ℝ) (hp : ∀ a, 0 < p a) (ht : ∑ a, p a = 1)
    (r : A → ℝ) (U : A → E ≃ₗᵢ[ℝ] E) (b : A → E)
    (hr : ∀ a, 0 < r a) (hc : ∀ a, r a < 1)
    (hf : ∀ (z : E) (V : Submodule ℝ E),
      (∀ a x, x-z ∈ V → b a + r a • U a x - z ∈ V) → V = ⊤)
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : ν = ∑ a, ENNReal.ofReal (p a) • ν.map (fun x => b a + r a • U a x)) :
    let χ := ∑ a, p a * (-Real.log (r a))
    let F (n : ℕ) (w : Fin n → A) (x : E) :=
      (List.ofFn w).foldr (fun a y => b a + r a • U a y) x
    let q (n : ℕ) (w : Fin n → A) := ∏ i, p (w i)
    let H (V : Submodule ℝ E) (n : ℕ) :=
      -∑ w : Fin n → A, q n w *
        Real.log (∑ v ∈ univ.filter (fun v : Fin n → A => ∀ x, F n v x - F n w x ∈ V), q n v)
    let inv (V : Submodule ℝ E) := ∀ a x, x ∈ V → U a x ∈ V
    let rate (V : Submodule ℝ E) (h : ℝ) := Tendsto (fun n : ℕ => H V n / n) atTop (𝓝 h)
    0 < χ ∧
    (∀ V, inv V → ∃ h, rate V h) ∧
    ∃ d : ℝ, 0 ≤ d ∧
      IsLeast {u : ℝ | ∃ (V : Submodule ℝ E) (h : ℝ), inv V ∧ rate V h ∧
        u = Module.finrank ℝ V + h/χ} d ∧
      (∀ᵐ z ∂ν, Tendsto (fun s => Real.log (ν.real (Metric.ball z s)) / Real.log s)
        (𝓝[>] 0) (𝓝 d)) ∧
      (∀ T : Set E, ν T ≠ 0 → ENNReal.ofReal d ≤ dimH T) ∧
      ∃ T : Set E, MeasurableSet T ∧ ν Tᶜ = 0 ∧ dimH T = ENNReal.ofReal d := by
  let D : SIFS A E := ⟨⟨p,fun a => (hp a).le,ht⟩,hp,r,U,b,hr,hc⟩
  have he := D.similarity_dimension hf (ν:=ν) (by rw [Measure.sum_fintype]; exact hν)
  refine ⟨D.chi_pos,fun V hv => ⟨_,D.coset_rate V ((D.stable_iff V).mpr hv)⟩,
    D.dim,D.dim_nn,?_,he.2⟩
  change IsLeast D.ScoresExplicit D.dim
  exact D.scores_eq.symm ▸ he.1

end SimilarityDimension
