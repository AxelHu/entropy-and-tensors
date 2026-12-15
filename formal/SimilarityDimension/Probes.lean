import SimilarityDimension.Dispersion

/-! Bounded suffix probes of the full affine parameter. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Real

abbrev Param (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E × (E →L[ℝ] E)

def mat (u : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E := u.toLinearIsometry.toContinuousLinearMap

def evalAt (z : E) (p : Param E) := p.1 + p.2 z

lemma eval_le (p : Param E) (z : E) : ‖evalAt z p‖ ≤ ‖p‖ * (1+‖z‖) := by
  rw [evalAt,mul_add,mul_one]
  exact (norm_add_le _ _).trans (add_le_add (norm_fst_le p)
    ((p.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_snd_le p) (norm_nonneg _))))

variable {A : Type*} [Fintype A] {m n : ℕ}

namespace SIFS

variable (D : SIFS A E)

def par (x : W A n) : Param E := (D.P x, mat (D.O x))

def Gap (x y : W A n) := ‖D.par x-D.par y‖

def Spans (b : ℕ) (δ : ℝ) := ∀ (p : Param E) (z : E), ‖z‖ ≤ D.radius →
    ∃ w : W A b, δ * ‖p‖ ≤ ‖evalAt (D.F w z) p‖

lemma impact_par (x y : W A n) (z : E) :
    D.impact x y z = ‖evalAt z (D.par x-D.par y)‖ := rfl

lemma par_eq (x y : W A n) (hp : D.par x = D.par y) (hl : D.L x = D.L y) :
    D.F x = D.F y := by
  have he : D.P x = D.P y := congrArg Prod.fst hp
  have ho (z : E) : D.O x z = D.O y z := congrArg (fun p : Param E => p.2 z) hp
  funext z
  rw [F,F,B_eq,B_eq,he,hl,ho]

lemma gap_rot (x y : W A n) (z : E) :
    ‖D.O x z-D.O y z‖ ≤ D.Gap x y * ‖z‖ :=
  ((D.par x-D.par y).2.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _))

lemma gap_shift (x y : W A n) : ‖D.P x-D.P y‖ ≤ D.Gap x y :=
  norm_fst_le (D.par x-D.par y)

lemma encounter_gap {b : ℕ} {δ s c C : ℝ} (h : D.Spans b δ) (hd : 0 < δ)
    {x y : W A n} (hp : (D.law n).p x = (D.law n).p y) (hl : D.L x = D.L y)
    (ha : c ≤ exp s * D.Gap x y) (hu : exp s * D.Gap x y ≤ C) :
    D.Encounter b s (δ*c) (C*(1+D.radius)) x y := by
  refine ⟨hp,hl,fun z hz => ?_,fun z hz => ?_⟩
  · refine (mul_le_mul_of_nonneg_left (D.gap_rot x y z) (exp_pos s).le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul hu (by linarith) (norm_nonneg _) ((by unfold Gap; positivity :
      0 ≤ exp s * D.Gap x y).trans hu)
  obtain ⟨u,hu'⟩ := h (D.par x-D.par y) z hz
  refine ⟨u,?_⟩
  rw [impact_par]
  constructor
  · refine (mul_le_mul_of_nonneg_left ha hd.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu' (exp_pos s).le
  · refine (mul_le_mul_of_nonneg_left (eval_le _ _) (exp_pos s).le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul hu (add_le_add_right (D.Fcap u hz) _) (by positivity)
      ((by unfold Gap; positivity : 0 ≤ exp s * D.Gap x y).trans hu)

end SIFS

end SimilarityDimension
