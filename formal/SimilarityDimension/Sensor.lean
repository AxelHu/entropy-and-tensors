import SimilarityDimension.Optics
import SimilarityDimension.LiftRow

/-! Taking out the common prefix scale turns equal reports into a uniform Euclidean error estimate. -/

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

def retina (D : SIFS A E) (j : ℕ) (x : W A n) (u : W A g) (w : W A m) :=
  (4:ℝ)^j • (D.P x+D.O x (D.B (cat (u,w))))

def impulse (D : SIFS A E) (j : ℕ) (x y : W A n) (w : W A f) :=
  (D.O w)⁻¹ ((D.O y)⁻¹ ((4:ℝ)^j • evalAt (D.B w) (D.par x-D.par y)))

omit [FiniteDimensional ℝ E] in
lemma retina_exact (D : SIFS A E) (j : ℕ) (x : W A n) (G : W A g) (w : W A m) :
    D.L x • D.retina j x G w = (4:ℝ)^j • D.B (cat (x,cat (G,w))) := by
  rw [retina,smul_comm (D.L x),smul_add,D.B_cat (x,cat (G,w)),←D.B_eq x]

omit [FiniteDimensional ℝ E] in
lemma NextTo.retina_error (hn : D.NextTo (j+l/2) x u) (he : Even l) (G : W A g) (w : W A m) :
    ‖D.retina j x G w - D.retina j u G w‖ ≤ D.halo*exp (-grain l)^2 := by
  rw [retina,retina,←smul_sub,←D.eval_diff,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact hn.pixels he (D.Bcap _)

omit [FiniteDimensional ℝ E] in
lemma NextTo.impulse_bound (hn : D.NextTo j x y) (w : W A f) :
    ‖D.impulse j x y w‖ ≤ D.halo := by
  rw [impulse,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact hn.bounded (D.Bcap _)

lemma Stable.impulse_norm (hv : D.Stable V) (j : ℕ) (x y : W A n) (w : W A f) :
    ‖V.starProjection (D.impulse j x y w)‖ =
    4^j * ‖evalAt (D.B w) (selectRows V (D.par x-D.par y))‖ := by
  rw [impulse,hv.unrotate,hv.unrotate,map_smul,norm_smul,
    Real.norm_of_nonneg (by positivity),select_eval]

lemma retina_snap (ht : n*D.high+octave j+2*grain l ≤ t)
    (G : W A g) (w w' : W A m) (hL : D.L x = D.L y)
    (he : D.lens t (x,G,w) = D.lens t (y,G,w')) :
    ‖D.retina j x G w-D.retina j y G w'‖ ≤ finrank ℝ E*exp (-grain l)^2 := by
  have h₀ := snap_le (t:=t) (x:=D.B (cat (x,cat (G,w)))) (y:=D.B (cat (y,cat (G,w'))))
    (Prod.mk.inj he).1
  apply le_of_mul_le_mul_left _ (D.Lpos x)
  nth_rw 1 [←Real.norm_of_nonneg (D.Lpos x).le]
  rw [←norm_smul,smul_sub,
    retina_exact,hL,retina_exact,←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans ?_
  rw [←D.exp_neg_ell y,←exp_octave,mul_comm (exp (-t)) (finrank ℝ E:ℝ),mul_left_comm (exp (octave j)),sq,
    mul_left_comm (exp (-(D.ell y)))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [←exp_add,←exp_add,←exp_add]
  exact exp_le_exp.mpr (by linarith [D.le_high y])

lemma within_blur (ht : n*D.high+octave j+2*grain l ≤ t)
    {G : W A g} {w w' : W A m} (he : Even l)
    (hxy : D.NextTo j x y) (hu : D.NextTo (j+l/2) x u) (hv : D.NextTo (j+l/2) y v)
    (hc : D.lens t (u,G,w) = D.lens t (v,G,w')) :
    ‖D.retina j x G w-D.retina j y G w'‖ ≤ (finrank ℝ E+2*D.halo)*exp (-grain l)^2 := by
  have hL := hu.1.symm.trans (hxy.1.trans hv.1)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.retina j u G w) _).trans ?_
  have h1 := norm_sub_le_norm_sub_add_norm_sub (D.retina j u G w) (D.retina j v G w') (D.retina j y G w')
  rw [norm_sub_rev (D.retina j v G w')] at h1
  linarith only [h1,hu.retina_error he G w,hv.retina_error he G w',retina_snap ht G w w' hL hc]

end SIFS

end SimilarityDimension
