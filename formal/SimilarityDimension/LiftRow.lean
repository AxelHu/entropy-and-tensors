import SimilarityDimension.Packets
import SimilarityDimension.Rotations

/-! Recovering an affine probe from an active displacement or an active rotation column. -/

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

def selectRows (V : Submodule ℝ E) (p : Param E) : Param E :=
  (V.starProjection p.1, V.starProjection.comp p.2)

lemma select_eval (V : Submodule ℝ E) (p : Param E) (z : E) :
    evalAt z (selectRows V p) = V.starProjection (evalAt z p) := by
  simp only [evalAt,selectRows,map_add,ContinuousLinearMap.comp_apply]

lemma row_select (V : Submodule ℝ E) (p : Param E) (i : Entries E) :
    |row V i p| ≤ ‖selectRows V p‖ := by
  refine (coord_bound _ _).trans ?_
  rcases i with ⟨_|a,b⟩
  · exact norm_fst_le (selectRows V p)
  · refine ((selectRows V p).2.le_opNorm (stdOrthonormalBasis ℝ E a)).trans ?_
    rw [OrthonormalBasis.norm_eq_one,mul_one]
    exact norm_snd_le _

lemma row_amp (D : SIFS A E) (V : Submodule ℝ E) (j : ℕ)
    (x y : W A n) (i : Entries E) :
    |amp (D.moving V) j x i-amp (D.moving V) j y i| ≤
    4^j * ‖selectRows V (D.par x-D.par y)‖ := by
  rw [amp_gap,moving,moving,←map_sub]
  exact mul_le_mul_of_nonneg_left (row_select _ _ _) (by positivity)

lemma Stable.unrotate (hv : D.Stable V) (w : W A n) (z : E) :
    ‖V.starProjection ((D.O w)⁻¹ z)‖ = ‖V.starProjection z‖ := by
  have hh : turn V (D.O w)⁻¹ = V := by
    have h₁ := turn_mul V (D.O w) (D.O w)⁻¹
    rw [mul_inv_cancel,turn_one,hv n] at h₁
    exact h₁.symm
  rw [←drop_shadow,←drop_shadow,turn_shadow,hh,←map_sub,LinearIsometryEquiv.norm_map]

omit [FiniteDimensional ℝ E] in
lemma eval_diff (D : SIFS A E) (x y : W A n) (z : E) :
    evalAt z (D.par x-D.par y) = D.P x+D.O x z - (D.P y+D.O y z) := by
  change D.P x-D.P y+(D.O x z-D.O y z)=_
  abel

end SIFS

end SimilarityDimension
