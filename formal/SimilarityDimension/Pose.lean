import SimilarityDimension.Meter
import SimilarityDimension.NoShift

/-! Similarity parameters; what two comparable translations with almost equal rotations do to a shared tail. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Pose (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  L : ℝ
  U : E ≃ₗᵢ[ℝ] E
  P : E

namespace SIFS
variable {A : Type*} [Fintype A] (D : SIFS A E) {n : ℕ}

def pose (x : W A n) : Pose E := ⟨D.L x,D.O x,D.P x⟩

end SIFS

namespace Pose
variable (x y : Pose E) {t K a δ c C R : ℝ}

def run (K : ℝ) (z : E) := (exp K * x.L) • (x.P + x.U z)

def Jump (R t c C δ : ℝ) :=
  x.L = y.L ∧ c ≤ exp t * ‖x.P-y.P‖ ∧ exp t * ‖x.P-y.P‖ ≤ C ∧
    ∀ z : E, ‖z‖ ≤ R → exp t * ‖x.U z - y.U z‖ ≤ δ

def vector (t : ℝ) := exp t • y.U.symm (x.P-y.P)

lemma norm_vector (t : ℝ) : ‖x.vector y t‖ = exp t * ‖x.P-y.P‖ := by
  rw [vector,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),LinearIsometryEquiv.norm_map]

lemma close_input (h : x.Jump y R t c C δ)
    (hl : a ≤ exp K * x.L) (ha : 0 < a) {z w : E} (hz : ‖z‖ ≤ R)
    (he : exp t * ‖x.run K z - y.run K w‖ ≤ a*δ) :
    ‖exp t • w - exp t • z - x.vector y t‖ ≤ 2*δ := by
  have hu : exp t * ‖(x.P+x.U z)-(y.P+y.U w)‖ ≤ δ := by
    rw [run,run,←h.1,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (ha.trans_le hl),
       mul_left_comm] at he
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hl (by positivity)).trans he) ha
  rw [vector,←smul_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    ←y.U.norm_map (w-z-_),map_sub,map_sub,LinearIsometryEquiv.apply_symm_apply]
  have e : y.U w - y.U z - (x.P-y.P) = (x.U z-y.U z) - ((x.P+x.U z)-(y.P+y.U w)) := by abel
  rw [e,two_mul]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (exp_pos _).le).trans
    (by rw [mul_add]; exact add_le_add (h.2.2.2 z hz) hu)

lemma same_input (h : x.Jump y R t c C δ) (hl : 0 ≤ exp K * x.L)
    (hu : exp K * x.L ≤ 1) {z : E} (hz : ‖z‖ ≤ R) :
    exp t * ‖x.run K z - y.run K z‖ ≤ C+δ := by
  rw [run,run,←h.1,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]
  have e : x.P+x.U z-(y.P+y.U z) = (x.P-y.P)+(x.U z-y.U z) := by abel
  rw [e]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hu)
    (exp_pos _).le).trans ?_
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le).trans
    (by rw [mul_add]; exact add_le_add h.2.2.1 (h.2.2.2 z hz))

end Pose

lemma SIFS.run_pose {A : Type*} [Fintype A] (D : SIFS A E) {n : ℕ}
    (K : ℝ) (x : W A n) (z : E) : (D.pose x).run K z = exp K • D.F x z := by
  change (exp K * D.L x) • (D.P x + D.O x z) = _
  rw [SIFS.F,D.B_eq x,←smul_add,mul_smul]

end SimilarityDimension
