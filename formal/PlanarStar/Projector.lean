import PlanarStar.Column

/-! A continuation argument: if any positive part of the low modes
remains, a definite fraction of its square can still be removed. -/

open Real Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 1050000
variable {ι : Type} [Fintype ι] {t : ℝ}

lemma gram_linear (f g : ℝ → ℝ → ℝ) (a b : ℝ) (x m : ι → ℝ) :
    gram (fun u v => a*f u v+b*g u v) x m = a*gram f x m+b*gram g x m := by
  simp only [gram,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

lemma gram_proj (x a : ι → ℝ) :
    gram projK x a = (2-C)*(∑ i,a i)^2+
      2*(C/3)*((∑ i,a i*cos (x i))^2+(∑ i,a i*sin (x i))^2) := by
  simp only [gram,projK,cos_sub,pow_two,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

lemma remove (h : Good t) (ht : 0 ≤ t) (x a : ι → ℝ) :
    (1-t)^2 * gram projK x a ≤ 40*gram (residual t) x a := by
  have hh (c z : ℝ) (hc : 1/4 ≤ c) (hz :
      ((1-t)*(c*z))^2 ≤ 2*gram (residual t) x a) :
      (1-t)^2*c*z^2 ≤ 8*gram (residual t) x a := by
    have h' : 0 ≤ c := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hc)
      (mul_nonneg h' (sq_nonneg ((1-t)*z)))
    linarith
  have hu := hh (2-C) (∑ i,a i) (by linarith [C_bounds.2]) (by
    simpa using test_mode h ht x a 1 0 0 (by simp))
  have hv := hh (C/3) (∑ i,a i*cos (x i)) (by linarith [C_bounds.1]) (by
    simpa using test_mode h ht x a 0 1 0 (by simpa using abs_cos_le_one))
  have hw := hh (C/3) (∑ i,a i*sin (x i)) (by linarith [C_bounds.1]) (by
    simpa using test_mode h ht x a 0 0 1 (by simpa using abs_sin_le_one))
  rw [gram_proj]
  linarith

lemma good_step (h : Good t) (ht : 0 ≤ t) : Good (t+(1-t)^2/40) := by
  intro ι _ x a
  have he : residual (t+(1-t)^2/40) = fun u v =>
      1*residual t u v+(-((1-t)^2/40))*projK u v := by
    ext u v; unfold residual; ring
  rw [he,gram_linear]
  linarith [remove h ht x a]

lemma positive_K : Good 1 := by
  let S := {u : ℝ | u ∈ Set.Icc 0 1 ∧ Good u}
  have h₀ : S.Nonempty := ⟨0,⟨le_rfl,zero_le_one⟩,fun _ _ x => residual_start x⟩
  have h₁ : BddAbove S := ⟨1,fun _ h => h.1.2⟩
  have hc : IsClosed S := by
    simp only [S,Good,Set.setOf_and,Set.setOf_forall]
    refine isClosed_Icc.inter (isClosed_iInter fun ι => isClosed_iInter fun _ =>
      isClosed_iInter fun x => isClosed_iInter fun a => isClosed_le continuous_const ?_)
    unfold gram residual
    fun_prop
  let t := sSup S
  have hm : t ∈ S := hc.csSup_mem h₀ h₁
  have hn := hm.1.1
  have hl := hm.1.2
  have ht : t+(1-t)^2/40 ∈ S := by
    refine ⟨⟨by positivity,?_⟩,good_step hm.2 hn⟩
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hl)]
  have h : t = 1 := by
    have hlo : t+(1-t)^2/40 ≤ t := le_csSup h₁ ht
    nlinarith
  rw [← h]
  exact hm.2

lemma gram_K_nonneg (x a : ι → ℝ) : 0 ≤ gram K x a := by
  have he : K = residual 1 := by ext u v; unfold K residual projK; ring
  rw [he]
  exact positive_K ι x a

end PlanarStar
