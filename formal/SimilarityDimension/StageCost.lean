import SimilarityDimension.Stage

/-! Uniform price of a stopped experiment, independent of the soft threshold and the tested depth. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real

variable {N M k : ℕ} {t K : ℝ}
  (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low)

omit [FiniteDimensional ℝ E] in
lemma shot_dist (x : Pose E) (hl : D.alpha ≤ exp K*x.L) (y z : W A n) (t : ℝ) :
    ‖exp t • D.shot K n x y - exp t • D.shot K n x z‖ =
      (exp K*x.L)*‖exp t • D.B y - exp t • D.B z‖ := by
  rw [←smul_sub,←smul_sub,shot,shot,Pose.run,Pose.run,←smul_sub,
    add_sub_add_left_eq_sub,←map_sub,norm_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),Real.norm_eq_abs,abs_of_pos (D.alpha_pos.trans_le hl),
    LinearIsometryEquiv.norm_map,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  ring

lemma within (s : Fin k) (n : ℕ) (t : ℝ) (x : Pose E) (hl : D.alpha ≤ exp K*x.L)
    (hu : exp K*x.L ≤ 1) :
    |(D.law n).H (fun y => look s t (D.shot K n x y)) - D.depthH t n| ≤ cellFee E D.tailCap := by
  refine dither_comp s _ (fun w => exp t • D.shot K n x w)
    (fun w => exp t • D.B w) ?_ ?_
  · intro y z _ _ hh
    rw [D.shot_dist x hl] at hh
    exact le_of_mul_le_mul_left
      (((mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hh).trans D.tailCap_big)
      D.alpha_pos
  intro y z _ _ hh
  rw [D.shot_dist x hl]
  exact ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hh).trans (Nat.cast_le.mpr D.tailCap_one)

def passFee := cellFee E (finrank ℝ E+2*D.radius) + cellFee E D.tailCap

lemma stage_price (s : Fin k) (hn : N+M+1 ≤ n) (ht : t+K ≤ n*D.low) :
    |channel (D.stopping h₁ h₂).law (D.law n)
      (fun z y => look s t (D.shot K n (D.stage z) y)) -
      (D.depthH (t+K) n - D.depthH t n)| ≤ D.passFee := by
  have he := D.stage_total h₁ h₂ s hn ht
  have hh := mean_abs (D.stopping h₁ h₂).law
    (fun z => (D.law n).H (fun y => look s t (D.shot K n (D.stage z) y)))
    (a:=D.depthH t n) (b:=cellFee E D.tailCap) (fun z hz =>
      D.within s n t (D.stage z) (D.stage_range h₁ h₂ z hz).1 (D.stage_range h₁ h₂ z hz).2)
  rw [channel_eq,passFee,abs_le]
  rw [abs_le] at he hh
  constructor <;> linarith

lemma stage_meter (k : ℕ) [NeZero k] (hn : N+M+1 ≤ n) (ht : t+K ≤ n*D.low) :
    |meter (D.stopping h₁ h₂).law (D.law n) k (fun z => D.shot K n (D.stage z)) t -
      (D.depthH (t+K) n - D.depthH t n)| ≤ D.passFee :=
  mean_abs _ _ (fun s _ => D.stage_price h₁ h₂ s hn ht)

end SIFS

end SimilarityDimension
