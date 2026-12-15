import SimilarityDimension.Confusion
import SimilarityDimension.Packets

/-! Scale conventions for the comparison of two affine camera reports. -/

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

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

def octave (j : ℕ) := (j:ℝ)*log 4
def grain (l : ℕ) := (l:ℝ)*(log 4/4)
def offset (j : ℕ) (L : ℝ) := octave j + log L

lemma octave_pos : 0 < log 4 := log_pos (by norm_num)
lemma octave_nn (j : ℕ) : 0 ≤ octave j := mul_nonneg (Nat.cast_nonneg _) octave_pos.le
lemma grain_nn (l : ℕ) : 0 ≤ grain l := mul_nonneg (Nat.cast_nonneg _) (by linarith [octave_pos])
lemma exp_octave (j : ℕ) : exp (octave j) = (4:ℝ)^j := by
  rw [octave,exp_nat_mul,exp_log (by norm_num)]
lemma exp_grain (he : Even l) : exp (-grain l)^2 = ((4:ℝ)^(l/2))⁻¹ := by
  rw [←exp_octave,←exp_neg,sq,←exp_add]
  obtain ⟨q,rfl⟩ := he
  rw [show (q+q)/2=q by omega,grain,octave,Nat.cast_add]
  congr 1
  ring
lemma exp_offset (j : ℕ) (hp : 0 < L) : exp (offset j L) = 4^j*L := by
  rw [offset,exp_add,exp_octave,exp_log hp]

def halo (D : SIFS A E) := factor E*(1+(D.radius:ℝ))
def blur (D : SIFS A E) := (finrank ℝ E:ℝ)+2*D.halo + factor E*D.radius

omit [FiniteDimensional ℝ E] in
lemma halo_nn (D : SIFS A E) : 0 ≤ D.halo := mul_nonneg factor_pos.le (by positivity)
omit [FiniteDimensional ℝ E] in
lemma blur_nn (D : SIFS A E) : 0 ≤ D.blur := by
  have := D.halo_nn
  have := factor_pos (E:=E)
  unfold blur;positivity

omit [FiniteDimensional ℝ E] in
lemma NextTo.tight (h₁ : D.NextTo (j+l/2) x y) (he : Even l) :
    4^j * D.Gap x y ≤ factor E * exp (-grain l)^2 := by
  rw [exp_grain he,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [mul_right_comm,←pow_add]
  exact h₁.2

lemma NextTo.close (h₁ : D.NextTo (j+l/2) x y) (he : Even l) (i : Entries E) :
    |amp (D.moving V) j x i - amp (D.moving V) j y i| ≤ factor E*exp (-grain l)^2 := by
  rw [amp_gap]
  exact (mul_le_mul_of_nonneg_left (D.moving_bound V x y i) (by positivity)).trans (h₁.tight he)

omit [FiniteDimensional ℝ E] in
lemma NextTo.bounded (h₁ : D.NextTo j x y) {z : E} (hz : ‖z‖ ≤ D.radius) :
    (4:ℝ)^j * ‖evalAt z (D.par x-D.par y)‖ ≤ D.halo := by
  refine (mul_le_mul_of_nonneg_left (eval_le _ _) (by positivity)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul h₁.2 (by linarith) (by positivity) factor_pos.le

omit [FiniteDimensional ℝ E] in
lemma NextTo.pixels (h₁ : D.NextTo (j+l/2) x y) (he : Even l) {z : E} (hz : ‖z‖ ≤ D.radius) :
    (4:ℝ)^j * ‖evalAt z (D.par x-D.par y)‖ ≤ D.halo*exp (-grain l)^2 := by
  refine (mul_le_mul_of_nonneg_left (eval_le _ _) (by positivity)).trans ?_
  rw [←mul_assoc,halo,mul_right_comm (factor E)]
  exact mul_le_mul (h₁.tight he) (by linarith) (by positivity)
    (mul_nonneg factor_pos.le (sq_nonneg _))

end SIFS

end SimilarityDimension
