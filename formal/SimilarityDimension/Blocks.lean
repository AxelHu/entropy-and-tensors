import SimilarityDimension.Effective
import DiagonalDimension.Wordsum

/-! A single record for the part of the orthogonal action whose word entropy is negligible. -/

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

variable (V : Submodule ℝ E)
def sideP (x : W A n) := shadow V (D.P x)
def sideRot (x : W A n) (z : E) := shadow V (D.O x z)
def color (x : W A n) := (((D.law n).p x,D.L x), D.sideRot V x)

lemma side_in (h : D.Stable V) (x : W A n) (z : E) :
    D.sideRot V x (shadow V z) = D.sideRot V x z := by
  rw [sideRot,sideRot,turn_shadow,h n,turn_shadow,h n]
  rw [shadow_smaller (V:=V) le_rfl]

lemma side_cat (h : D.Stable V) (x : W A n) (y : W A m) :
    D.sideP V (cat (x,y)) = (D.L y)⁻¹ • D.sideP V x + D.sideRot V x (D.sideP V y) := by
  simp only [sideP,P_cat,map_add,map_smul,D.side_in V h]
  rfl

lemma sideRot_cat (h : D.Stable V) (x : W A n) (y : W A m) :
    D.sideRot V (cat (x,y)) = D.sideRot V x ∘ D.sideRot V y := by
  funext z
  exact (congrArg (fun u : E ≃ₗᵢ[ℝ] E => shadow V (u z)) (D.O_cat (x,y))).trans
    (D.side_in V h x (D.O y z)).symm

lemma color_cat (h : D.Stable V) {x x' : W A n} {y y' : W A m}
    (hx : D.color V x = D.color V x') (hy : D.color V y = D.color V y') :
    D.color V (cat (x,y)) = D.color V (cat (x',y')) := by
  simp only [color,Prod.mk.injEq] at hx hy
  simp only [color,p_cat,L_cat,D.sideRot_cat V h,hx.1.1,hx.1.2,hx.2,hy.1.1,hy.1.2,hy.2]

lemma sum_cat (h : D.Stable V) (a : W A n) (b : W A m) {k : ℕ}
    (x : Fin k → W A n) (y : Fin k → W A m)
    (hx : ∀ i, D.color V (x i) = D.color V a) (hy : ∀ i, D.color V (y i) = D.color V b) :
    (∑ i, D.sideP V (cat (x i,y i))) = (D.L b)⁻¹ • (∑ i, D.sideP V (x i)) +
      D.sideRot V a (∑ i, D.sideP V (y i)) := by
  have he i : D.sideRot V (x i) = D.sideRot V a := (Prod.mk.inj (hx i)).2
  have hf i : D.L (y i) = D.L b := (Prod.mk.inj (Prod.mk.inj (hy i)).1).2
  simp only [D.side_cat V h,he,hf,sum_add_distrib,←Finset.smul_sum]
  simp only [sideRot,map_sum]

end SIFS

end SimilarityDimension
