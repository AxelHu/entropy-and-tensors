import SimilarityDimension.Sensor

/-! Source shift after the common intervening word, with the first part of that word kept fixed. -/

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

omit [FiniteDimensional ℝ E] in
lemma retina_prefix (D : SIFS A E) (j : ℕ) (x y : W A n) (G : W A g) (w : W A m) :
    D.retina j x G w - D.retina j y G w =
    (4:ℝ)^j • evalAt (D.B (cat (G,w))) (D.par x-D.par y) := by
  rw [retina,retina,←smul_sub,eval_diff]

omit [FiniteDimensional ℝ E] in
lemma retina_tail (D : SIFS A E) (j : ℕ) (y : W A n) (G : W A g) (w w' : W A m) :
    D.retina j y G w - D.retina j y G w' =
    D.O y (D.O G (D.closeUp (offset j (D.L G)) w-D.closeUp (offset j (D.L G)) w')) := by
  rw [retina,retina,←smul_sub,add_sub_add_left_eq_sub,←map_sub,B_cat,B_cat,
    add_sub_add_left_eq_sub,←smul_sub,←map_sub,closeUp,closeUp,←smul_sub,
    exp_offset j (D.Lpos _),←smul_smul]
  simp only [map_smul]

omit [FiniteDimensional ℝ E] in
lemma impulse_image (D : SIFS A E) (j : ℕ) (x y : W A n) (w : W A f) (r : W A k) :
    D.O y (D.O (cat (w,r)) ((D.O r)⁻¹ (D.impulse j x y w))) =
      (4:ℝ)^j • evalAt (D.B w) (D.par x-D.par y) := by
  rw [impulse,O_cat,mul_apply]
  have hh (g : Spin E) (p : E) : g (g⁻¹ p)=p := g.apply_symm_apply p
  rw [hh,hh,hh]

omit [FiniteDimensional ℝ E] in
lemma NextTo.replace (hn : D.NextTo j x y) {z u : E} (h : ‖u-z‖ ≤ R) :
    ‖(4:ℝ)^j • evalAt u (D.par x-D.par y) -
      (4:ℝ)^j • evalAt z (D.par x-D.par y)‖ ≤ factor E*R := by
  rw [←smul_sub,evalAt,evalAt,add_sub_add_left_eq_sub,←map_sub,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hh : ‖(D.par x-D.par y).2 (u-z)‖ ≤ D.Gap x y * ‖u-z‖ :=
    D.gap_rot x y (u-z)
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul hn.2 h (norm_nonneg _) factor_pos.le

omit [FiniteDimensional ℝ E] in
lemma B_first (D : SIFS A E) (w : W A f) (r : W A k) (p : W A m) :
    ‖D.B (cat (cat (w,r),p))-D.B w‖ ≤ D.L w*D.radius := by
  have hh : D.B (cat (cat (w,r),p)) = D.B (cat (w,cat (r,p))) := by
    simp only [B_cat,L_cat,O_cat,mul_apply,smul_add,map_add,mul_smul,map_smul,add_assoc]
  rw [hh];exact D.B_close _

end SIFS

end SimilarityDimension
