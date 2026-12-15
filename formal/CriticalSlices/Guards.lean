import CriticalSlices.SpinSpan

/-! Compactness supplies a bounded menu of possible prefix words. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {B : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {A : Type u} [Fintype A] (D : SIFS A E) (z : E)

lemma guards : ∃ H : Finset (List A), ∃ c : ℝ, 0 < c ∧
    ∀ g ∈ D.K, ∀ v ∈ sweep D z, ‖v‖ = 1 →
      ∃ w ∈ H, c ≤ |⟪((g * D.rot w)⁻¹) z,v⟫| := by
  let K := (D.K:Set (Spin E)) ×ˢ (sphere (0:E) 1 ∩ (sweep D z : Set E))
  have hk : IsCompact K := D.K_closed.isCompact.prod
    ((isCompact_sphere _ _).inter_right (sweep D z).closed_of_finiteDimensional)
  let c (i : ℕ) := 1/((i:ℝ)+1)
  let U (a : List A × ℕ) := {p : Spin E × E | c a.2 < |⟪mat ((p.1 * D.rot a.1)⁻¹) z,p.2⟫|}
  have ho (a) : IsOpen (U a) := isOpen_lt continuous_const (by fun_prop)
  have hu : K ⊆ ⋃ a, U a := by
    rintro ⟨g,v⟩ ⟨hg,hv,h⟩
    obtain ⟨w,hw⟩ := sweep_positive D z hg h (by simpa using hv)
    have ht : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨i,hi⟩ := (ht.eventually_lt_const hw).exists
    exact Set.mem_iUnion.mpr ⟨(w,i),hi⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho hu
  refine ⟨s.image Prod.fst,c (s.sup Prod.snd),by unfold c;positivity,?_⟩
  intro g hg v hv he
  have h : (g,v) ∈ K := ⟨hg,by simpa using he,hv⟩
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hs h)
  obtain ⟨ha',hi⟩ := Set.mem_iUnion.mp ha
  refine ⟨a.1,mem_image_of_mem _ ha',le_trans ?_ (le_of_lt
    (show c a.2 < |⟪((g * D.rot a.1)⁻¹) z,v⟫| from hi))⟩
  unfold c
  gcongr
  exact le_sup (f:=Prod.snd) ha'

lemma unit_away {T S : Submodule ℝ E} (h : T < S) :
    ∃ v ∈ S, v ∈ Tᗮ ∧ ‖v‖ = 1 := by
  obtain ⟨x,hx,hy⟩ := Set.not_subset.mp (show ¬ (S : Set E) ⊆ (T : Set E) from h.not_ge)
  have h₀ : shadow T x ≠ 0 := mt (zero_shadow T).mp hy
  have h₁ : shadow T x ∈ S := by
    rw [←zero_shadow,shadow_smaller h.le]
    exact (zero_shadow _).mpr hx
  exact ⟨‖shadow T x‖⁻¹ • shadow T x, S.smul_mem _ h₁,
    Tᗮ.smul_mem _ (Tᗮ.starProjection_apply_mem x),by
      rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]⟩

end FixedSlices
