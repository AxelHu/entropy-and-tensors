import SimilarityDimension.Channel
import SimilarityDimension.Dither

/-! The price of resampling at one resolution, using just two possible signals and a shared discrete shift. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real
variable {Ω Γ X Y : Type*} [Fintype Ω] [Fintype Γ]

variable {B : Type*} [Fintype B] (μ : Law Ω) (ν : Law B) (σ : Law Γ)
    (r : Γ → Bool → Ω)

open Real Module
variable {m : ℕ} [NeZero m]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def meter (m : ℕ) [NeZero m] (F : Ω → B → E) (t : ℝ) :=
  mean (uniform (Fin m)) fun s => channel μ ν fun w y => look s t (F w y)

def pulse (m : ℕ) [NeZero m] (F : Bool → B → E) (t : ℝ) :=
  mean (uniform (Fin m)) fun s => JS ν fun b y => look s t (F b y)

lemma pulse_small (F : Bool → B → E) (t : ℝ)
    (h : ∀ y, ‖exp t • (F false y - F true y)‖*m < 1) :
    pulse ν m F t ≤ (finrank ℝ E : ℝ)/m := by
  refine (mean_mono _ (fun s => js_cap ν (fun b y => look s t (F b y)))).trans ?_
  rw [mean_mul (uniform (Fin m)) ν
    (fun s y => mark (look s t (F false y) ≠ look s t (F true y)))]
  rw [←mean_const ν ((finrank ℝ E : ℝ)/m)]
  exact mean_mono _ fun y => dither_loss (by rw [←smul_sub]; exact h y)

lemma nested {t : ℝ} {x y : E} {s : Fin m}
    (h : look s (t+width m) x = look s (t+width m) y) :
    look s (t-width m) x = look s (t-width m) y := by
  apply look_nest
  rw [sub_add_cancel]
  exact look_nest h

lemma pulse_mono (m : ℕ) [NeZero m] (F : Bool → B → E) (t : ℝ) :
    pulse ν m F (t-width m) ≤ pulse ν m F (t+width m) :=
  mean_mono _ fun _ => js_mono ν _ _ (fun _ _ _ _ => nested)

lemma pulse_mean (hr : ∀ b, maps σ μ (fun x => r x b))
    (m : ℕ) [NeZero m] (F : Ω → B → E) (t : ℝ) :
    mean σ (fun x => pulse ν m (fun b => F (r x b)) (t+width m) -
      pulse ν m (fun b => F (r x b)) (t-width m)) ≤
    meter μ ν m F (t+width m) - meter μ ν m F (t-width m) := by
  unfold pulse meter
  simp_rw [←mean_sub]
  rw [mean_mul σ (uniform (Fin m))
    (fun x s => JS ν (fun b y => look s (t+width m) (F (r x b) y)) -
      JS ν (fun b y => look s (t-width m) (F (r x b) y)))]
  exact mean_mono _ fun s => channel_pair μ ν σ r hr
    (fun w y => look s (t+width m) (F w y)) (fun w y => look s (t-width m) (F w y))
    (fun _ _ _ _ => nested)

theorem pulse_test (hr : ∀ b, maps σ μ (fun x => r x b))
    (m : ℕ) [NeZero m] (F : Ω → B → E) (t : ℝ) {a : ℝ} {G : Γ → Prop}
    (h : ∀ x, 0 < σ.p x → G x →
      a + (finrank ℝ E:ℝ)/m ≤ pulse ν m (fun b => F (r x b)) (t+width m))
    (hg : ∀ x, 0 < σ.p x → G x → ∀ y,
      ‖exp (t-width m) • (F (r x false) y-F (r x true) y)‖*m < 1) :
    a * mean σ (fun x => mark (G x)) ≤
      meter μ ν m F (t+width m) - meter μ ν m F (t-width m) := by
  rw [←mean_left]
  refine le_trans (mean_le _ (fun x hx => ?_)) (pulse_mean μ ν σ r hr m F t)
  by_cases he : G x
  · rw [mark_true he,mul_one]
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl
      (pulse_small ν (fun b => F (r x b)) _ (hg x hx he))).trans (h x hx he))
  rw [mark_false he,mul_zero]
  exact sub_nonneg.mpr (pulse_mono _ _ _ _)

end SimilarityDimension
