import SimilarityDimension.Scarce
import SimilarityDimension.Surprise
import SimilarityDimension.Increment

/-! There is a short conditional list of fine cells containing at least seven eighths of the mass. -/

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

lemma magnified_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, ∀ (m : ℕ) (a : ℝ), D.Ready m a h →
      CE (D.law m) (fun w => bucket (D.closeUp a w)) (fun w => cellAt (exp (-h)^2)
        (D.closeUp a w)) ≤ (2*D.dim+ε)*h := by
  obtain ⟨C,_,hc⟩ := D.increment (by linarith : 0 < ε/4)
  filter_upwards [eventually_ge_atTop (2*(C+cellFee E (finrank ℝ E))/ε)] with h hh
  intro m a hr
  let k (w : W A m) := bucket (D.closeUp a w)
  let f (w : W A m) := cellAt (exp (-h)^2) (D.closeUp a w)
  have hd : f = D.observe (a+2*h) := by
    funext w
    unfold f observe snap cellAt closeUp
    rw [smul_smul,sq,←exp_add,←exp_neg,←exp_add];congr 3;ring
  have h₁ : CE (D.law m) f k ≤ cellFee E (finrank ℝ E) := by
    refine reading_fee (D.law m) f (D.closeUp a) fun x y he' => ?_
    exact (cell_bound (sq_pos_of_pos (exp_pos _)) he').trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (exp_pos _).le hr.unit))
  have h₂ : (D.law m).H f ≤ (D.law m).H k + (D.dim+ε/4)*(2*h) + C := by
    rw [hd]
    exact hc m a (2*h) (by linarith [hr.2.1]) (by linarith [hr.2.2,D.high_pos])
  change CE (D.law m) k f ≤ _
  rw [CE,H_swap]
  rw [CE] at h₁
  linarith only [h₁,h₂,(div_le_iff₀ he).mp hh]

theorem typical {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, ∀ (m : ℕ) (a : ℝ), D.Ready m a h →
      pct (D.law m) (fun x => ¬Heavy (D.law m) (D.closeUp a) (exp (-h))
        ((2*D.dim+ε)*h) x) ≤ 1/8 := by
  let d := ε/32
  have hd : 0 < d := by unfold d; positivity
  let b := |2*D.dim-d|
  have hb : 0 ≤ b := abs_nonneg _
  filter_upwards [D.scarce hd (by positivity : 0 < d/(b+1)),D.magnified_cost hd,
    eventually_gt_atTop 0] with h h1 h2 hh
  intro m a hr
  let k (w : W A m) := bucket (D.closeUp a w)
  let f (w : W A m) := cellAt (exp (-h)^2) (D.closeUp a w)
  have hu := (surprise_floor (D.law m) k f (L:=(2*D.dim-d)*h) (U:=(2*D.dim+ε)*h)).trans (h2 m a hr)
  rw [abs_mul,abs_of_pos hh] at hu
  have hl := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < b+1)).mp (h1 m a hr)) hh.le
  let P := pct (D.law m) (Popular (D.law m) k f ((2*D.dim-d)*h))
  let Q := pct (D.law m) (fun x => ¬Popular (D.law m) k f ((2*D.dim+ε)*h) x)
  change (2*D.dim-d)*h+_ * Q-b*h*P ≤ _ at hu
  change P*(b+1)*h ≤ _ at hl
  change Q ≤ _
  have hp : 0 ≤ P := pct_nn _ _
  have hq : 0 ≤ Q := pct_nn _ _
  apply (mul_le_mul_iff_right₀ (mul_pos he hh)).mp
  unfold d at *
  linarith only [hu,hl,mul_nonneg hp hh.le,mul_nonneg hq (mul_pos he hh).le,mul_pos he hh]

end SIFS

end SimilarityDimension
