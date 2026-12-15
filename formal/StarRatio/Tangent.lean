import StarRatio.Uniform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-! Computing the uniform angular moments by differentiating a reflection identity. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000

lemma diff_average {F G : ℝ → Shell E → ℝ}
    (hf : ∀ t, Continuous (F t))
    (hg : Continuous (fun z : ℝ × Shell E => G z.1 z.2))
    (h : ∀ x t, HasDerivAt (fun a => F a x) (G t x) t)
    (hz : ∀ t, (∫ x, F t x ∂uniform E)=0) :
    (∫ x, G 0 x ∂uniform E) = 0 := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_univ (X:=Shell E))).exists_bound_of_continuousOn hg.continuousOn
  have hs : Set.Icc (-1:ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  have hg0 : Continuous (G 0) := hg.comp (continuous_const.prodMk continuous_id)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (μ:=uniform E) (bound:=fun _ => C) hs
    (Eventually.of_forall fun x => (hf x).aestronglyMeasurable)
    (avg_int (hf 0)) hg0.aestronglyMeasurable
    (Eventually.of_forall fun a t ht => hC (t,a) ⟨ht,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun a t _ => h a t)).2
  simp_rw [hz] at hd
  exact hd.unique (hasDerivAt_const (0:ℝ) (0:ℝ))

omit [Nontrivial E] in
lemma reflection_mixed_zero (x z : E) (h : ⟪x,z⟫=0) (n : ℕ) :
    (∫ u, ⟪x,(u:E)⟫^n * ⟪z,(u:E)⟫ ∂uniform E) = 0 := by
  let e := (ℝ ∙ z)ᗮ.reflection
  have hx : e x=x := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h)
  have hz : e z= -z := Submodule.reflection_orthogonalComplement_singleton_eq_neg z
  have ht := (turn_preserve e).integral_comp (turn e).measurableEmbedding
    (fun u => ⟪x,(u:E)⟫^n * ⟪z,(u:E)⟫)
  have he (u : Shell E) : ⟪x,(turn e u:E)⟫^n * ⟪z,(turn e u:E)⟫ =
      -(⟪x,(u:E)⟫^n * ⟪z,(u:E)⟫) := by
    have a := e.inner_map_map x (u:E)
    have b := e.inner_map_map z (u:E)
    rw [hx] at a
    rw [hz,inner_neg_left] at b
    change ⟪x,e u⟫^n * ⟪z,e u⟫ = _
    rw [a,← b,mul_neg,neg_neg]
  simp only [he,integral_neg] at ht
  linarith

lemma tangent (x z : E) (h : ⟪x,z⟫=0) (hn : ‖x‖=‖z‖) (n : ℕ) :
    (n+1:ℝ)*(∫ u, ⟪x,(u:E)⟫^n * ⟪z,(u:E)⟫^2 ∂uniform E) =
      ∫ u, ⟪x,(u:E)⟫^(n+2) ∂uniform E := by
  let a := fun u : Shell E => ⟪x,(u:E)⟫
  let b := fun u : Shell E => ⟪z,(u:E)⟫
  let F := fun (t : ℝ) u => (a u+t*b u)^(n+1) * (b u-t*a u)
  let G := fun (t : ℝ) u => (n+1:ℝ)*(a u+t*b u)^n*b u*(b u-t*a u)
      + (a u+t*b u)^(n+1)*(-a u)
  have ha : Continuous a := continuous_const.inner continuous_subtype_val
  have hb : Continuous b := continuous_const.inner continuous_subtype_val
  have hz (t) : (∫ u, F t u ∂uniform E)=0 := by
    have ho : ⟪x+t • z, z-t • x⟫=0 := by
      simp only [inner_add_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
        h,real_inner_comm x z,real_inner_self_eq_norm_sq,hn]
      ring
    simpa only [F,a,b,inner_add_left,inner_sub_left,real_inner_smul_left]
      using reflection_mixed_zero _ _ ho (n+1)
  have hd (u : Shell E) (t : ℝ) : HasDerivAt (fun v => F v u) (G t u) t := by
    have h₁ := (((hasDerivAt_id' t).mul_const (b u)).const_add (a u)).pow (n+1)
    have h₂ := ((hasDerivAt_id' t).mul_const (a u)).const_sub (b u)
    simpa only [F,G,one_mul,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] using h₁.mul h₂
  have hg : Continuous (fun w : ℝ × Shell E => G w.1 w.2) := by
    unfold G
    fun_prop
  have ht := diff_average (F:=F) (G:=G) (fun t => by unfold F;fun_prop) hg hd hz
  have he (u : Shell E) : G 0 u=(n+1:ℝ)*(a u^n*b u^2)-a u^(n+2) := by
    unfold G
    ring
  simp_rw [he] at ht
  rw [integral_sub (avg_int (by fun_prop)) (avg_int (by fun_prop)),integral_const_mul] at ht
  exact sub_eq_zero.mp ht

end StarRatio
