import SimilarityDimension.Silent

/-! Every displacement has a tangent velocity controlling its entire active projection. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}


open Submodule

lemma some_velocity (hc : IsClosed (H : Set (Spin E))) {z : E}
    (hz : z ∈ active H) (hn : z ≠ 0) :
    ∃ X : Op E, Jet H X ∧ ‖X‖ ≤ 1 ∧ 0 < ‖X z‖ := by
  have ht : z ∉ silent H := fun hs =>
    hn (inner_self_eq_zero.mp ((mem_orthogonal _ _).mp hz _ hs))
  rw [silent_mem] at ht
  push Not at ht
  obtain ⟨X,hx,he⟩ := ht
  have ha : 0 < ‖X‖ := norm_pos_iff.mpr fun e => he (by rw [e];rfl)
  refine ⟨‖X‖⁻¹ • X,hx.smul_pos hc (by positivity),?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ ha.ne']
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hb : 0 < ‖X z‖ := norm_pos_iff.mpr he
  positivity

theorem velocity (hc : IsClosed (H : Set (Spin E))) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : E, ∃ X : Op E, Jet H X ∧ ‖X‖ ≤ 1 ∧
      d * ‖(active H).starProjection z‖ ≤ ‖X z‖ := by
  let η (n : ℕ) := 1/((n:ℝ)+1)
  let I := {X : Op E // Jet H X ∧ ‖X‖ ≤ 1}
  let U (n : ℕ) := ⋃ X : I, {z : E | η n < ‖X.val z‖}
  let S := sphere (0 : E) 1 ∩ (active H : Set E)
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right (active H).closed_of_finiteDimensional
  have hu (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun X =>
    isOpen_lt continuous_const X.val.continuous.norm
  have h : S ⊆ ⋃ n, U n := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa using hz.1
    obtain ⟨X,hx,hb,he⟩ := some_velocity hc hz.2 (line_nonzero hn)
    obtain ⟨n,hk⟩ := exists_nat_one_div_lt he
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨X,hx,hb⟩,hk⟩⟩
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover U hu h
  refine ⟨η (t.sup id),by unfold η;positivity,fun z => ?_⟩
  let v := (active H).starProjection z
  by_cases hh : v = 0
  · exact ⟨0,(tangent H hc).zero_mem,by simp,by change _*‖v‖ ≤ _;simp [hh]⟩
  have hp := norm_pos_iff.mpr hh
  have hn : ‖v‖⁻¹ • v ∈ S :=
    ⟨by rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne'],(active H).smul_mem _ ((active H).starProjection_apply_mem _)⟩
  obtain ⟨n,hnt,hz⟩ := Set.mem_iUnion₂.mp (ht hn)
  obtain ⟨X,hX⟩ := Set.mem_iUnion.mp hz
  have h1 : z-v ∈ silent H := (orthogonal_orthogonal (silent H)).le
    (sub_starProjection_mem_orthogonal (K:=active H) z)
  have h2 := (silent_mem.mp h1) _ X.property.1
  rw [map_sub,sub_eq_zero] at h2
  refine ⟨_,X.property.1,X.property.2,?_⟩
  change η n < ‖X.val (‖v‖⁻¹ • v)‖ at hX
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),←h2,lt_inv_mul_iff₀ hp] at hX
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (le_sup (f:=id) hnt)) _)) hp.le).trans hX.le

end SimilarityDimension
