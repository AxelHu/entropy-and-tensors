import SimilarityDimension.Stage
import SimilarityDimension.Rotations

/-! Two-point similarity control for a stopped prefix with fixed-length truncation. -/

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


def closeUp (a : ℝ) (x : W A m) := exp a • D.B x

def Scene (X : W A m → E) (α β R : ℝ) : Prop :=
  ∃ (U : Spin E) (t : ℝ), α ≤ t ∧ t ≤ β ∧
    ∀ x y, ‖X x-X y - t • U (D.B x-D.B y)‖ ≤ R

variable {D}

lemma Scene.upper (hc : D.Scene X α β R) (ha : 0 ≤ α) (x y : W A m) :
    ‖X x-X y‖ ≤ β * (2*D.radius:ℝ) + R := by
  obtain ⟨U,t,ht,hu,hh⟩ := hc
  have hb : ‖D.B x-D.B y‖ ≤ 2*D.radius := by
    linarith [norm_sub_le (D.B x) (D.B y),D.Bcap x,D.Bcap y]
  have he := norm_le_norm_sub_add (X x-X y) (t • U (D.B x-D.B y))
  rw [norm_smul,Real.norm_of_nonneg (ha.trans ht),U.norm_map] at he
  linarith only [he,hh x y,mul_le_mul hu hb (norm_nonneg _) ((ha.trans ht).trans hu)]

lemma Scene.scale (hc : D.Scene X α β R) (hs : 0 ≤ s) :
    D.Scene (fun x => s • X x) (s*α) (s*β) (s*R) := by
  obtain ⟨U,t,ht,hu,hh⟩ := hc
  refine ⟨U,s*t,mul_le_mul_of_nonneg_left ht hs,mul_le_mul_of_nonneg_left hu hs,fun x y => ?_⟩
  rw [←smul_sub,←smul_smul,←smul_sub,norm_smul,Real.norm_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (hh x y) hs

lemma Scene.next (hc : D.Scene X α β R) (ha : 0 ≤ α)
    {f : W A m → W A m} (hd : D.Scene (D.B ∘ f) a b C) (hp : 0 ≤ a) :
    D.Scene (X ∘ f) (α*a) (β*b) (R+β*C) := by
  obtain ⟨U,t,ht,hu,hh⟩ := hc
  obtain ⟨V,q,hq,hv,hi⟩ := hd
  refine ⟨U*V,t*q,mul_le_mul ht hq hp (ha.trans ht),
    mul_le_mul hu hv (hp.trans hq) ((ha.trans ht).trans hu),fun x y => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t • U (D.B (f x)-D.B (f y))) _).trans
    (add_le_add (hh _ _) ?_)
  rw [mul_apply,←smul_smul,←map_smul U q,←smul_sub,←map_sub,norm_smul,
    Real.norm_of_nonneg (ha.trans ht),U.norm_map]
  exact mul_le_mul hu (hi x y) (norm_nonneg _) ((ha.trans ht).trans hu)

lemma Scene.pull (hc : D.Scene X α β R) (ha : 0 < α) {u : ℝ}
    {x y : W A m} (h : ‖X x-X y‖ ≤ u) :
    α * ‖D.B x-D.B y‖ ≤ u+R := by
  obtain ⟨U,t,ht,_,hh⟩ := hc
  have he := norm_le_norm_sub_add (t • U (D.B x-D.B y)) (X x-X y)
  rw [norm_smul,Real.norm_of_nonneg (ha.le.trans ht),U.norm_map,norm_sub_rev (t • _)] at he
  linarith only [he,hh x y,h,mul_le_mul_of_nonneg_right ht (norm_nonneg (D.B x-D.B y))]

end SIFS

end SimilarityDimension
