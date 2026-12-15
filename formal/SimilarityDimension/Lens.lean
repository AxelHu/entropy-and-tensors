import SimilarityDimension.Terminal

/-! A finite camera with a freely revealed intervening word and a sufficiently deep, but still finite, suffix. -/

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
variable {g : ℕ} {t : ℝ}
abbrev source (g m : ℕ) := indep (D.law g) (D.law m)

omit [FiniteDimensional ℝ E] in
lemma source_pos (g m : ℕ) (x : W A g × W A m) : 0 < (D.source g m).p x :=
  mul_pos (words_pos _ D.pos _) (words_pos _ D.pos _)

def portrait (t : ℝ) (x : W A n × W A g × W A m) :=
  D.observe t (cat (x.1,cat x.2))

def lens (t : ℝ) (x : W A n × W A g × W A m) := (D.portrait t x,x.2.1)

lemma portrait_cost (n g m : ℕ) (ht : t ≤ m * D.low) :
    mi (indep (D.law n) (D.source g m)) Prod.fst (D.portrait t) ≤ n*D.s+D.toll := by
  have he : t ≤ (↑(g+m):ℝ) * D.low :=
    ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) D.low_pos.le)
  exact (mi_map (maps_pair (D.law n) (D.source g m) (maps_id (D.law n))
    (maps_cat D.μ g m)) Prod.fst (fun x => D.observe t (cat x))).le.trans (D.survey_bound n he)

lemma lens_cost (n g m : ℕ) (ht : t ≤ m * D.low) :
    mi (indep (D.law n) (D.source g m)) Prod.fst (D.lens t) ≤ n*D.s+D.toll+g*D.h := by
  let μ := indep (D.law n) (D.source g m)
  let f (x : W A n × W A g × W A m) := x.2.1
  refine (mi_mono μ Prod.fst (D.lens t) (D.portrait t)).trans
    (add_le_add (D.portrait_cost n g m ht) ?_)
  refine (CE_mono μ (D.portrait t) _ f (fun _ _ e h => Prod.ext e h)).trans
    ((CE_le _ _ _).trans_eq ?_)
  exact ((maps_snd (D.law n) (D.source g m)).entropy Prod.fst).trans
    (((maps_fst (D.law g) (D.law m)).entropy id).trans (words_H _ D.pos g))

lemma distant (ht : n*D.high ≤ t) (x y : W A n × W A g × W A m)
    (he : D.lens t x = D.lens t y) (hl : D.L x.1 = D.L y.1) :
    ‖D.P x.1 - D.P y.1‖ ≤ ((finrank ℝ E + 2*D.radius:ℕ):ℝ) := by
  have hb : ‖D.B (cat (x.1,cat x.2))-D.B (cat (y.1,cat y.2))‖ ≤
      D.L y.1 * finrank ℝ E := by
    refine (snap_le (t:=t) (x:=D.B (cat (x.1,cat x.2))) (y:=D.B (cat (y.1,cat y.2))) (Prod.mk.inj he).1).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [←D.exp_neg_ell]
    exact exp_le_exp.mpr (neg_le_neg ((D.le_high y.1).trans ht))
  have hd : ‖D.B x.1-D.B y.1‖ ≤ D.L y.1 * (((finrank ℝ E+2*D.radius:ℕ):ℝ)) := by
    have h1 := dist_triangle (D.B x.1) (D.B (cat (x.1,cat x.2))) (D.B y.1)
    have h2 := dist_triangle (D.B (cat (x.1,cat x.2))) (D.B (cat (y.1,cat y.2))) (D.B y.1)
    rw [dist_comm (D.B x.1) (D.B (cat _))] at h1
    simp only [dist_eq_norm] at h1 h2
    have hx := D.B_close (x.1,cat x.2)
    have hy := D.B_close (y.1,cat y.2)
    simp only [hl] at hx
    push_cast
    linarith
  rw [D.B_eq x.1,D.B_eq y.1,hl,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (D.Lpos _)] at hd
  exact le_of_mul_le_mul_left hd (D.Lpos _)

end SIFS

end SimilarityDimension
