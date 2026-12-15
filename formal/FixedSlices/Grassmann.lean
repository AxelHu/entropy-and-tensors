import SimilarityDimension.QuotientEntropy

/-! The compactness and local rank constancy needed for varying quotient directions. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Submodule
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

lemma rank_le {V W : Submodule ℝ E} (h : ‖shadow W - shadow V‖ < 1) :
    finrank ℝ V ≤ finrank ℝ W := by
  let f := W.orthogonalProjection.toLinearMap.comp V.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have h₀ : W.starProjection (x:E) = 0 := congrArg Subtype.val hx
  have he : (shadow W - shadow V) (x:E) = x := by
    rw [ContinuousLinearMap.sub_apply,(zero_shadow V).mpr x.property,sub_zero]
    exact (by simpa only [h₀,zero_add] using split_shadow W (x:E))
  have hh := (shadow W - shadow V).le_opNorm (x:E)
  rw [he] at hh
  by_contra hne
  have hx' : (x:E) ≠ 0 := fun e => hne (Subtype.ext e)
  exact (not_lt.mpr hh) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx') h)

lemma shadow_point {V : ℕ → Submodule ℝ E} {P : E →L[ℝ] E}
    (h : Tendsto (fun i => shadow (V i)) atTop (𝓝 P)) (x : E) :
    Tendsto (fun i => shadow (V i) x) atTop (𝓝 (P x)) :=
  ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto P).comp h

lemma projection_limit {V : ℕ → Submodule ℝ E} {P : E →L[ℝ] E}
    (h : Tendsto (fun i => shadow (V i)) atTop (𝓝 P)) :
    ∃ W : Submodule ℝ E, P = shadow W := by
  let U := LinearMap.range P.toLinearMap
  refine ⟨Uᗮ,?_⟩
  simp only [shadow,orthogonal_orthogonal]
  symm
  ext x
  apply eq_starProjection_of_mem_orthogonal (show P x ∈ U from ⟨x,rfl⟩)
  rw [mem_orthogonal]
  rintro _ ⟨y,rfl⟩
  have hh := ((tendsto_const_nhds (x:=x)).sub (shadow_point h x)).inner (𝕜:=ℝ)
    (shadow_point h y)
  rw [real_inner_comm]
  apply tendsto_nhds_unique hh
  refine tendsto_const_nhds.congr' ?_
  filter_upwards with i
  symm
  rw [drop_shadow]
  exact (mem_orthogonal (V i) _).mp ((V i)ᗮ.starProjection_apply_mem y) _
    ((V i).starProjection_apply_mem x)

lemma compact_shadows (V : ℕ → Submodule ℝ E) :
    ∃ W : Submodule ℝ E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => shadow (V (φ i))) atTop (𝓝 (shadow W)) ∧
      ∀ᶠ i in atTop, finrank ℝ (V (φ i)) = finrank ℝ W := by
  have hm (i : ℕ) : shadow (V i) ∈ Metric.closedBall (0:E →L[ℝ] E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_bound _ one_pos.le fun x => by
      rw [one_mul]; exact shadow_bound _ _
  obtain ⟨P,_,φ,hφ,h⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x:=fun i => shadow (V i)) hm
  obtain ⟨W,rfl⟩ := projection_limit (V:=fun i => V (φ i)) h
  refine ⟨W,φ,hφ,h,?_⟩
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ one_pos)] with i hi
  change dist (shadow (V (φ i))) (shadow W) < 1 at hi
  exact (rank_le (by rwa [←dist_eq_norm,dist_comm])).antisymm
    (rank_le (by rwa [←dist_eq_norm]))

end FixedSlices
