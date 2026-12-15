import SimilarityDimension.Light

/-! Recursive ball weights with a finite list of feasible first-block labels. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω Γ K X E : Type*} [Fintype Ω] [Fintype Γ] [NormedAddCommGroup E]

open Real

theorem Light.step (μ : Law Ω) (ν : Law Γ) (f : Ω × Γ → E) (k : Ω → K) (j : Ω → X)
    (b : Ω → ℝ) (θ r a c : ℝ)
    (hc : ∀ z : E, ∃ bins : K → Finset X, (∀ t, ((bins t).card:ℝ) ≤ exp c) ∧
      ∀ x y, ‖f (x,y) - z‖ ≤ r → j x ∈ bins (k x))
    (ht : mean μ (fun x => exp (-θ*(surprise μ k j x - (b x+c)))) ≤ 1)
    (hl : ∀ x, Light ν (fun y => f (x,y)) θ r (exp (a + b x))) :
    Light (indep μ ν) f θ r (exp a) := by
  choose u huv hu using hl
  let g (x : Ω) := surprise μ k j x - (b x+c)
  let v (p : Ω × Γ) := g p.1 + u p.1 p.2
  refine ⟨v,?_,fun z => ?_⟩
  · rw [mean_indep μ ν (fun x y => exp (-θ * (g x + u x y)))]
    refine le_trans (mean_mono _ ?_) ht
    intro x
    simp_rw [mul_add,exp_add,mean_left]
    exact mul_le_of_le_one_right (exp_pos _).le (huv x)
  · obtain ⟨B,hB,hbe⟩ := hc z
    have hb := mul_le_mul_of_nonneg_left (surprise_budget μ k j B hB) (exp_pos (a-c)).le
    rw [←exp_add,sub_add_cancel,←mean_left] at hb
    rw [mean_indep μ ν (fun x y => pay f r v z (x,y))]
    refine le_trans (mean_mono μ fun x => ?_) hb
    by_cases hx : j x ∈ B (k x)
    · rw [if_pos hx]
      have he := mul_le_mul_of_nonneg_left (hu x z) (exp_pos (g x)).le
      rw [←mean_left,←exp_add, show g x + (a + b x) = a - c + surprise μ k j x by
        unfold g; ring,exp_add] at he
      refine le_trans (mean_mono ν fun y => ?_) he
      by_cases h : ‖f (x,y)-z‖ ≤ r <;> simp [pay,v,h,exp_add]
    rw [if_neg hx,mul_zero]
    have he (y : Γ) : ¬ ‖f (x,y)-z‖ ≤ r := fun h => hx (hbe x y h)
    simp [pay,he]

variable [InnerProductSpace ℝ E]

lemma Light.image {μ : Law Ω} {f : Ω → E} {θ r M : ℝ}
    (h : Light μ f θ r M) (U : E ≃ₗᵢ[ℝ] E) (v : E) {t : ℝ} (ht : 0 < t) :
    Light μ (fun x => v + t • U (f x)) θ (t*r) M := by
  obtain ⟨u,hu,hz⟩ := h
  refine ⟨u,hu,fun z => ?_⟩
  let a := U.symm (t⁻¹ • (z-v))
  refine le_trans ?_ (hz a)
  have ha : z = v + t • U a := by
    simp only [a,LinearIsometryEquiv.apply_symm_apply,smul_inv_smul₀ ht.ne',add_sub_cancel]
  refine mean_mono μ fun x => ?_
  simp only [pay]
  rw [ha,add_sub_add_left_eq_sub,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht,LinearIsometryEquiv.norm_map]
  simp only [mul_le_mul_iff_right₀ ht,le_refl]

end SimilarityDimension
