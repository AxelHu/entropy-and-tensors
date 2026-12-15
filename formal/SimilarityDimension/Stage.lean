import SimilarityDimension.JumpBill
import SimilarityDimension.StopLaw
import SimilarityDimension.DitherCost

/-! Stopping yields the same total observation as the fixed-length experiment up to a bounded bill. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

lemma mean_abs {Ω : Type*} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) {a b : ℝ}
    (h : ∀ x, 0 < μ.p x → |f x-a| ≤ b) :
    |mean μ f - a| ≤ b := by
  rw [abs_le]
  have h₁ := mean_le μ (fun x hx => (abs_le.mp (h x hx)).1)
  have h₂ := mean_le μ (fun x hx => (abs_le.mp (h x hx)).2)
  simp only [mean_sub,mean_const] at h₁ h₂
  exact ⟨h₁,h₂⟩

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real

variable {N M k : ℕ} {t K : ℝ}
  (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low)

def stage (z : Slips A N M) : Pose E := D.pose (D.stamp z.1 z.2)
def alpha := exp (-(3*D.high))

omit [FiniteDimensional ℝ E] in
lemma alpha_pos : 0 < D.alpha := exp_pos _

omit [FiniteDimensional ℝ E] in
lemma stage_range (z : Slips A N M) (hz : 0 < (D.stopping h₁ h₂).law.p z) :
    D.alpha ≤ exp K * (D.stage z).L ∧ exp K * (D.stage z).L ≤ 1 := by
  have he := D.ticket_pos (u:=D.ell (D.stem z.1 z.2)) z.2.2.2 (K:=K)
    ((D.stopping h₁ h₂).pos hz)
  change D.alpha ≤ exp K * D.L (D.stamp z.1 z.2) ∧ exp K * D.L (D.stamp z.1 z.2) ≤ 1
  rw [←exp_neg_ell,←exp_add,stamp,ell_cat,alpha,exp_le_exp,exp_le_one_iff]
  constructor <;> linarith

lemma stage_total (s : Fin k) (hn : N+M+1 ≤ n) (ht : t+K ≤ n*D.low) :
    |(indep (D.stopping h₁ h₂).law (D.law n)).H
      (fun w => look s t (D.shot K n (D.stage w.1) w.2)) - D.depthH (t+K) n| ≤
      cellFee E (finrank ℝ E + 2*D.radius) := by
  rw [depthH,←(D.maps_filled h₁ h₂ hn).entropy]
  refine dither_near s _ (fun w => exp t • D.shot K n (D.stage w.1) w.2)
    (fun w => exp (t+K) • D.B (D.filled w)) ?_
  intro w
  dsimp only [stage,shot]
  rw [run_pose,←mul_smul,←exp_add]
  exact D.pad_scaled (by omega) _ _ ht

def tailCap := ⌈(finrank ℝ E:ℝ) / D.alpha⌉₊

omit [FiniteDimensional ℝ E] in
lemma tailCap_big : D.alpha * D.tailCap ≥ (finrank ℝ E : ℝ) := by
  rw [ge_iff_le,mul_comm,←div_le_iff₀ D.alpha_pos]
  exact Nat.le_ceil _

omit [FiniteDimensional ℝ E] in
lemma tailCap_one : finrank ℝ E ≤ D.tailCap := by
  have he : D.alpha ≤ 1 := exp_le_one_iff.mpr (by linarith [D.high_pos])
  exact Nat.cast_le (α:=ℝ) |>.mp (D.tailCap_big.trans (mul_le_of_le_one_left
    (Nat.cast_nonneg _) he))

end SIFS

end SimilarityDimension
