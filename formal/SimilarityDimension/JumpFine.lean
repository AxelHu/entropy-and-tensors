import SimilarityDimension.Pose

/-! Fine nested observations detect a jump using the finite prohibition on nearly stationary translations. -/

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

variable {k : ℕ} [NeZero k] {t c C δ a K : ℝ}

def shot (K : ℝ) (n : ℕ) (x : Pose E) (w : W A n) := x.run K (D.B w)

omit [NeZero k] in
lemma look_close {s : Fin k} {u v : E}
    (h : look s (t+width k) u = look s (t+width k) v) :
    exp (width k)*(exp t * ‖u-v‖) ≤ (finrank ℝ E:ℝ) := by
  have he := dither_bound h
  rwa [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_add,
    mul_comm (exp t),mul_assoc] at he

lemma jump_detect (r : Bool → Pose E) (ha : 0 < a)
    (hl : a ≤ exp K*(r false).L)
    (h : (r false).Jump (r true) D.radius t c C (δ/2))
    (hw : (finrank ℝ E:ℝ) ≤ exp (width k) * (a*(δ/2)))
    (hd : 0 < δ)
    (hs : ∀ z : E, c ≤ ‖z‖ → ‖z‖ ≤ C →
      ¬ Offer (D.law n) (fun x y => ‖D.zoom t y - D.zoom t x - z‖ ≤ δ) δ) :
    testFee δ ≤ pulse (D.law n) k (fun b => D.shot K n (r b)) (t+width k) := by
  rw [←mean_const (uniform (Fin k)) (testFee δ)]
  refine mean_mono _ fun s => js_gain _ _ hd (hs ((r false).vector (r true) t)
    (by rw [Pose.norm_vector]; exact h.2.1)
    (by rw [Pose.norm_vector]; exact h.2.2.1)) ?_
  intro x y e
  have hv := Pose.close_input _ _ h hl ha (D.Bcap x) (w:=D.B y)
    (le_of_mul_le_mul_left ((look_close e).trans hw) (exp_pos _))
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv

omit [FiniteDimensional ℝ E] [NeZero k] in
lemma jump_hidden (x y : Pose E) (hl : 0 ≤ exp K*x.L) (hu : exp K*x.L ≤ 1)
    (h : x.Jump y D.radius t c C δ) (hw : (C+δ)*k < exp (width k)) (w : W A n) :
    ‖exp (t-width k) • (D.shot K n x w - D.shot K n y w)‖*k < 1 := by
  have he := Pose.same_input _ _ h hl hu (D.Bcap w)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_sub,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_lt_iff₀ (exp_pos _),one_mul]
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_lt hw

end SIFS

end SimilarityDimension
