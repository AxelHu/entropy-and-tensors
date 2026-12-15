import SimilarityDimension.Speed
import DiagonalDimension.Fluctuation
import SimilarityDimension.Overhead

/-! Clock discrepancy bounds with arbitrarily small linear coefficient. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

def driftCost (n : ℕ) := mean (D.law n) fun x => |D.ell x - n * D.chi|

lemma drift_sq (n : ℕ) :
    mean (D.law n) (fun w => (D.ell w - n * D.chi)^2) = n * power D.μ D.step := by
  have hh := dev_energy D.μ (fun _ : Fin n => D.step)
  simpa only [dev,chi,ell_eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (show mean (D.law n) (fun w => (dev D.μ (fun _ => D.step) w)^2) =
      ∑ _ : Fin n, power D.μ D.step from hh)

lemma drift_le {ε : ℝ} (he : 0 < ε) (m : ℕ) :
    D.driftCost m ≤ m*ε + power D.μ D.step / ε := by
  by_cases hm : m = 0
  · subst m
    have hp : 0 ≤ power D.μ D.step := mean_nn _ (fun a => sq_nonneg (centered D.μ D.step a))
    simpa [driftCost,ell_eq] using div_nonneg hp he.le
  let a := m*ε
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) he
  have hz (u : ℝ) : |u| ≤ a + u^2 / a := by
    rw [←sub_le_iff_le_add',le_div_iff₀ ha]
    nlinarith [sq_nonneg (|u|-a),sq_abs u,mul_nonneg (abs_nonneg u) ha.le]
  have h := mean_mono (D.law m) (fun x => hz (D.ell x - (m:ℝ) * D.chi))
  rw [mean_add,mean_const,mean_div,D.drift_sq,mul_div_mul_left _
    _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm) : (0:ℝ)<m).ne'] at h
  exact h

lemma clock_le {b : ℝ} (hm : |m*D.chi - b| ≤ D.chi) :
    mean (D.law m) (fun x => |D.ell x - b|) ≤ D.driftCost m + D.chi := by
  have he (x : W A m) := (abs_sub_le (D.ell x) (m * D.chi) b).trans (add_le_add le_rfl hm)
  have h := mean_mono (D.law m) he
  rwa [mean_add,mean_const] at h

lemma round_clock {b : ℝ} (hb : 0 ≤ b) :
    ∃ m : ℕ, |m * D.chi - b| ≤ D.chi := by
  refine ⟨⌈b / D.chi⌉₊,?_⟩
  have hl := (div_le_iff₀ D.chi_pos).mp (Nat.le_ceil (b / D.chi))
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hb D.chi_pos.le)) D.chi_pos
  rw [add_mul,div_mul_cancel₀ _ D.chi_pos.ne'] at hu
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

end SIFS

end SimilarityDimension
