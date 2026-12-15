import SimilarityDimension.RayError
import SimilarityDimension.Avoidance

/-! Detectable separation anywhere in two microcells controls one fixed active affine probe. -/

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

def Resolves (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (δ h : ℝ) :=
  exp (-(δ/2*h))+2*factor E*exp (-h)^2 ≤ exp (-(δ/4*h))

omit [FiniteDimensional ℝ E] in
lemma resolves (hd : 0 < δ) (hu : δ ≤ 1) : ∀ᶠ h : ℝ in atTop, Resolves E δ h := by
  filter_upwards [late_decay (by linarith : δ/4 < δ/2) 2,
    late_decay (by linarith : δ/4 < 2) (4*factor E)] with h h₁ h₂
  rw [Resolves,sq,←exp_add,show -h+ -h = -(2*h) by ring]
  linarith only [h₁,h₂]

lemma Apart.visible (h : D.Apart V j l τ x y) (he : Even l)
    (hu : 128*τ ≤ δ/4*(log 4/4)) (hr : Resolves E δ (grain l)) :
    exp (-(δ/2*grain l)) ≤ 4^j * ‖selectRows V (D.par x-D.par y)‖ := by
  obtain ⟨u,v,hu',hv',i,hi⟩ := h
  have ht : exp (-(δ/4*grain l)) ≤ exp (-(128*τ*l)) := by
    rw [grain,exp_le_exp,neg_le_neg_iff,mul_left_comm _ (l:ℝ)]
    exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  let F (x : W A n) := amp (D.moving V) j x i
  have ha : |F x-F u| ≤ _ := hu'.close (V:=V) he i
  have hb : |F y-F v| ≤ _ := hv'.close (V:=V) he i
  have hc : |F x-F y| ≤ _ := D.row_amp V j x y i
  have hh : |F u-F v| ≤ |F x-F u|+|F x-F y|+|F y-F v| := by
    have h₁ := abs_sub_le (F u) (F x) (F y)
    rw [abs_sub_comm (F u) (F x)] at h₁
    exact (abs_sub_le _ (F y) _).trans (add_le_add h₁ le_rfl)
  unfold Resolves at hr
  change _ < |F u-F v| at hi
  linarith only [hi,hh,hr,ht,ha,hb,hc]

lemma Apart.detectable (h : D.Apart V j l τ x y) (he : Even l)
    (hu : 128*τ ≤ δ/4*(log 4/4)) (hr : Resolves E δ (grain l)) (hv : D.Stable V)
    (w : W A f) (hm : ‖V.starProjection (D.impulse j x y w)‖ < exp (-(δ*grain l))) :
    ‖evalAt (D.B w) (selectRows V (D.par x-D.par y))‖ <
      exp (-(δ/2*grain l))*‖selectRows V (D.par x-D.par y)‖ := by
  rw [hv.impulse_norm] at hm
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (4:ℝ)^j)).mp
  rw [mul_left_comm]
  refine hm.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left (h.visible he hu hr) (exp_pos _).le))
  rw [←exp_add]
  exact le_of_eq (by congr 1;ring)

end SIFS

end SimilarityDimension
