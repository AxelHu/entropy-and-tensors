import SimilarityDimension.Magnify

/-! The overly popular cells have vanishing mass uniformly at every starting magnification. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

lemma scarce {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in atTop, ∀ (m : ℕ) (a : ℝ), D.Ready m a h →
      pct (D.law m) (Heavy (D.law m) (D.closeUp a) (exp (-h)) ((2*D.dim-ε)*h)) ≤ δ := by
  let d := (finrank ℝ E:ℝ)
  let R := (2*d + 2*D.radius)/D.alpha
  let C := crowd E (0+4*D.radius)
  obtain ⟨c,hc,ht⟩ := D.large_ambient (by linarith : D.dim-ε/4 < D.dim) R
  have ht' : ∀ᶠ h : ℝ in atTop, 2*h ∈ {t | ∀ m : ℕ, t ≤ m*D.low →
      ∃ G : W A m → Prop, pct (D.law m) (fun y => ¬G y) ≤ exp (-(c*t)) ∧
        Narrow (D.law m) D.B G (R*exp (-t)) (exp (-((D.dim-ε/4)*t)))} :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually ht
  filter_upwards [ht',late_exp (by linarith : 0 < 2*c) (2/δ),
    late_exp (by linarith : 0 < ε/2) (2*C/δ)] with h hh h1 h2
  intro m a hr
  obtain ⟨G,hb,hg⟩ := hh m hr.room
  obtain ⟨q,hq,hx⟩ := hr.first
  rw [←maps_pct hq,pct_prod]
  refine le_trans (mean_le _ fun i hi => ?_) (mean_const _ _).le
  let X := D.closeUp a ∘ D.joins i
  let s := exp (-h)
  have hs : 0 < s := exp_pos _
  have hd' : s^2 = exp (-(2*h)) := by unfold s;rw [sq,←exp_add];congr 1;ring
  have hn : Narrow (D.law m) X G ((0+d)*s^2) (exp (-((D.dim-ε/4)*(2*h)))) := by
    refine (hx i hi).narrow D.alpha_pos ?_ hg
    rw [←hd',←mul_assoc D.alpha,show D.alpha*R=2*d+2*D.radius by
      unfold R;exact mul_div_cancel₀ _ D.alpha_pos.ne']
    exact le_of_eq (by ring)
  letI := D.letters
  let z : W A m := Classical.choice inferInstance
  have hc' := list_ball (D.law m) (D.closeUp a) ((2*D.dim-ε)*h)
    (by positivity : (0:ℝ) ≤ 4*D.radius) (le_refl (0:ℝ)) hs hr.unit (X z) (exp_pos _).le
    (fun w _ => (hx i hi).bound hs.le hr.unit w z) hn
  refine (pct_split _ _ G).trans ((add_le_add hb
    ((pct_mono _ fun y hy => ⟨hy.1,D.joins i y,hy.2,by simp⟩).trans hc')).trans ?_)
  rw [←exp_add,show (2*D.dim-ε)*h + -((D.dim-ε/4)*(2*h)) = -(ε/2*h) by ring,
    show c*(2*h)=2*c*h by ring,exp_neg,exp_neg,←div_eq_mul_inv]
  change (exp _)⁻¹ + C / exp _ ≤ δ
  rw [←one_div]
  linarith [(div_lt_iff₀ hd).mp h1,(div_lt_iff₀ hd).mp h2,
    (div_lt_iff₀ (exp_pos (2*c*h))).mpr
      (show 1 < δ/2*exp (2*c*h) by linarith [(div_lt_iff₀ hd).mp h1]),
    (div_lt_iff₀ (exp_pos (ε/2*h))).mpr
      (show C < δ/2*exp (ε/2*h) by linarith [(div_lt_iff₀ hd).mp h2])]

end SIFS

end SimilarityDimension
