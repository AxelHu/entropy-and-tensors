import SimilaritySlices.Hochman

/-! Slice bounds for every invariant direction, in standard mathematical notation. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Filter Topology

theorem slice_formula_explicit
    {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : A → ℝ) (hp : ∀ a, 0 < p a) (ht : ∑ a, p a = 1)
    (r : A → ℝ) (U : A → E ≃ₗᵢ[ℝ] E) (b : A → E)
    (hr : ∀ a, 0 < r a) (hc : ∀ a, r a < 1)
    (hf : ∀ (z : E) (V : Submodule ℝ E),
      (∀ a x, x-z ∈ V → b a + r a • U a x - z ∈ V) → V = ⊤)
    (X : Set E) (hk : IsCompact X) (hn : X.Nonempty)
    (hx : ∀ a, ∀ x ∈ X, b a + r a • U a x ∈ X)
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
    ∃ d : ℝ, IsLeast {u : ℝ | ∃ (V : Submodule ℝ E) (h : ℝ), inv V ∧ rate V h ∧
        u = Module.finrank ℝ V + h/χ} d ∧
    ∀ V : Submodule ℝ E, inv V → ∃ h : ℝ, rate V h ∧
      ∀ᵐ x ∂ν, x ∈ X ∧
        ENNReal.ofReal (d - h/χ) ≤ dimH {z ∈ X | z - x ∈ V} ∧
        dimH {z ∈ X | z - x ∈ V} ≤ Module.finrank ℝ V ∧
        (d = Module.finrank ℝ V + h/χ →
          dimH {z ∈ X | z - x ∈ V} = Module.finrank ℝ V) := by
  let D : SIFS A E := ⟨⟨p,fun a => (hp a).le,ht⟩,hp,r,U,b,hr,hc⟩
  have hu := D.unique (ν:=ν) (by rw [Measure.sum_fintype]; exact hν)
  rw [hu]
  have he := D.supported hk.isClosed hn hx
  refine ⟨D.dim, ?_,fun V hv => ?_⟩
  · change IsLeast D.ScoresExplicit D.dim
    rw [D.scores_eq]
    exact D.invariant_minimum hf
  · have h := (D.stable_iff _).mpr hv
    refine ⟨_,D.coset_rate V h, ?_⟩
    filter_upwards [he,D.exact_slice_lower V h hk he] with x hx' hl
    have ht' := SIFS.slice_upper V X x
    refine ⟨hx',hl,ht',fun heq => le_antisymm ht' ?_⟩
    change D.dim = Module.finrank ℝ V + (D.down V h).rate / D.chi at heq
    rwa [heq,add_sub_cancel_right,ENNReal.ofReal_natCast] at hl

end SimilarityDimension
