import DiagonalDimension.ScaleGain
import DiagonalDimension.Keep

/-! Compare projection deficits on finite grid scales with the summed perturbation gains. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (s X : Ω → I → ℝ) (ν : Law Γ) (Z : Γ → I → ℝ)
  (S : Finset I)

omit [Fintype I] in
lemma deficit_mean :
    mean μ (fun x => deficit (post μ s x) (keep S) (X/s)) =
      signal μ s X - signal μ s (trim S X) := by
  rw [signal_eq,signal_eq,←mean_sub]
  refine mean_eq μ fun x _ => ?_
  unfold deficit gridH
  simp only [tags,keep_tag,Pi.div_apply,keep_div]
  rfl

theorem pressure :
    mean μ (fun x => deficit ν (keep S) (atScale (s x) Z)) ≤
      signal μ s X - signal μ s (trim S X) + gain μ s X ν Z + fee I 2 := by
  rw [←deficit_mean,gain_eq,←mean_add]
  refine (mean_mono μ fun x =>
    projected_gain (post μ s x) (X/s) ν (atScale (s x) Z) (keep S)).trans_eq ?_
  rw [mean_add μ (fun x => _ + _) (fun _ => fee I 2),mean_const]

variable {A : Type*} [Fintype A] [DecidableEq A] (ρ : A → Law Γ) (Y : A → Γ → I → ℝ)

/-- A lower bound for the noise deficit on the quotient by one
coordinate must be paid for by the source's deficit on the same
quotient or by the entropy gains of individual translations. -/
theorem pressure_bound (B : Finset A) :
    mean μ (fun x => deficit (joint ρ) (keep S) (atScale (s x) (tally Y B))) ≤
      signal μ s X - signal μ s (trim S X) + fee I 2 + fee I (B.card+1) +
      ∑ a ∈ B, (gain μ s X (ρ a) (Y a) + fee I 2) := by
  linarith [pressure μ s X (joint ρ) (tally Y B) S,gain_family μ s X ρ Y B]

end DiagonalDimension
