import CriticalSlices.Prune

/-! A line sweeps an invariant space, uniformly over initial rotations. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {B : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {A : Type u} [Fintype A] (D : SIFS A E) (z : E)

omit [FiniteDimensional ℝ E] in
def sweep : Submodule ℝ E := Submodule.span ℝ {x | ∃ g : Spin E, g ∈ D.K ∧ g z = x}

omit [FiniteDimensional ℝ E] in
lemma spin_mem {g : Spin E} (h : g ∈ D.K) : g z ∈ sweep D z :=
  Submodule.subset_span ⟨g,h,rfl⟩

omit [FiniteDimensional ℝ E] in
lemma sweep_mem : z ∈ sweep D z := spin_mem D z D.K.one_mem

lemma sweep_stable : D.Stable (sweep D z) := by
  rw [D.stable_iff]
  intro a x hx
  have h : sweep D z ≤ turn (sweep D z) (D.U a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact spin_mem D z (D.K.mul_mem (D.U_mem a) hg)
  exact h hx

open Submodule

lemma sweep_positive {g : Spin E} (hg : g ∈ D.K)
    {v : E} (hv : v ∈ sweep D z) (h : ‖v‖ = 1) :
    ∃ w : List A, 0 < |⟪((g * D.rot w)⁻¹) z,v⟫| := by
  by_contra! he
  have h₁ : ∀ x ∈ D.K, ⟪((g*x)⁻¹) z,v⟫ = 0 := by
    let f (x : Spin E) := ⟪mat ((g*x)⁻¹) z,v⟫
    have hf : Continuous f := by unfold f;fun_prop
    intro x hx
    apply closure_minimal (s:=Set.range D.rot)
      (t:={y | f y = 0}) _ (isClosed_eq hf continuous_const) (D.rot_dense hx)
    rintro _ ⟨w,rfl⟩
    exact abs_nonpos_iff.mp (he w)
  have h₂ : sweep D z ≤ (ℝ ∙ v)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply (mem_orthogonal' _ _).mpr
    intro y hy
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
    have e := h₁ _ (D.K.mul_mem (D.K.inv_mem hg) (D.K.inv_mem hx))
    rw [mul_inv_cancel_left,inv_inv] at e
    rw [real_inner_smul_right,e,mul_zero]
  have hv' := (mem_orthogonal _ _).mp (h₂ hv) v (mem_span_singleton_self _)
  rw [real_inner_self_eq_norm_sq,h,one_pow] at hv'
  exact one_ne_zero hv'

end FixedSlices
