import SimilarityDimension.PriceTilt

/-! An interpolating small-ball estimate and extraction of a common large piece. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {Ω Γ K X E : Type*} [Fintype Ω] [Fintype Γ] [NormedAddCommGroup E]

def pay (f : Ω → E) (r : ℝ) (u : Ω → ℝ) (z : E) (x : Ω) :=
  if ‖f x - z‖ ≤ r then Real.exp (u x) else 0

omit [Fintype Ω] in
lemma pay_nn (f : Ω → E) (r : ℝ) (u : Ω → ℝ) (z : E) (x : Ω) :
    0 ≤ pay f r u z x := by unfold pay; split <;> positivity

def Light (μ : Law Ω) (f : Ω → E) (θ r M : ℝ) :=
  ∃ u : Ω → ℝ, mean μ (fun x => Real.exp (-θ * u x)) ≤ 1 ∧
    ∀ z : E, mean μ (pay f r u z) ≤ M

variable {μ : Law Ω} {ν : Law Γ} {f : Ω → E} {θ r M : ℝ}

theorem Light.trivial (h : 1 ≤ M) : Light μ f θ r M := by
  refine ⟨fun _ => 0,by simp,fun z => ?_⟩
  refine (mean_mono μ (g:=fun _ => (1:ℝ)) ?_).trans (by simpa)
  intro x
  unfold pay
  split <;> simp

theorem Light.equiv (e : Ω ≃ Γ) (he : maps μ ν e) {g : Γ → E}
    (h : Light μ (fun x => g (e x)) θ r M) : Light ν g θ r M := by
  obtain ⟨u,hu,hz⟩ := h
  refine ⟨u ∘ e.symm,?_,fun z => ?_⟩
  · rw [←he]
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hu
  · rw [←he]
    simpa only [pay,Function.comp_apply,Equiv.symm_apply_apply] using hz z

def Piece (μ : Law Ω) (f : Ω → E) (r M e : ℝ) :=
  ∃ g : Ω → Prop,
    mean μ (fun x => if g x then (0:ℝ) else 1) ≤ e ∧
    ∀ z : E, mean μ (fun x => if g x ∧ ‖f x - z‖ ≤ r then (1:ℝ) else 0) ≤ M

lemma Light.piece (h : Light μ f θ r M) (hp : 0 ≤ θ) (a : ℝ) :
    Piece μ f r (Real.exp a * M) (Real.exp (-θ*a)) := by
  obtain ⟨u,hu,hz⟩ := h
  refine ⟨fun x => -a ≤ u x, ?_, fun z => ?_⟩
  · have hb := mul_le_mul_of_nonneg_left hu (Real.exp_pos (-θ*a)).le
    rw [mul_one] at hb
    refine le_trans ?_ hb
    rw [←mean_left]
    refine mean_mono _ fun x => ?_
    split
    · positivity
    next hx =>
      rw [←Real.exp_add,Real.one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left (not_le.mp hx).le hp]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hz z) (Real.exp_pos _).le)
    rw [←mean_left]
    refine mean_mono _ fun x => ?_
    split
    next hx =>
      rw [pay,if_pos hx.2,←Real.exp_add,Real.one_le_exp_iff]
      linarith [hx.1]
    exact mul_nonneg (Real.exp_pos _).le (pay_nn _ _ _ _ _)

end SimilarityDimension
