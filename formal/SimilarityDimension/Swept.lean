import SimilarityDimension.NormalView
import SimilarityDimension.Ribbon

/-! Geometry of the outer and middle scales under a simultaneous arc translation. -/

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

variable {D} {H : Subgroup (Spin E)} {z : E} {v : Lead A m} {M η P : ℝ}

def Outer (D : SIFS A E) (X : W A m → E) (s : ℝ) := D.Scene X D.alpha 1 (2*D.radius*s^2)
def Middle (D : SIFS A E) (v : Lead A m) (s : ℝ) := D.Scene (D.B ∘ D.joins v) (s*D.alpha) s (2*D.radius*s^2)

omit [FiniteDimensional ℝ E] in
lemma Outer.combine (hx : D.Outer X s) (hv : D.Middle v s) (hs : 0 ≤ s) :
    D.Scene (X ∘ D.joins v) (D.alpha*(s*D.alpha)) s (4*D.radius*s^2) := by
  have he := Scene.next hx D.alpha_pos.le hv (mul_nonneg hs D.alpha_pos.le)
  rw [one_mul,show 2*(D.radius:ℝ)*s^2+1*(2*D.radius*s^2)=4*D.radius*s^2 by ring] at he
  exact he

omit [FiniteDimensional ℝ E] in
lemma Outer.within (hx : D.Outer X s) (hv : D.Middle v s)
    (hs : 0 ≤ s) (h₁ : s ≤ 1) (x y : W A m) :
    ‖X (D.joins v x) - X (D.joins v y)‖ ≤ 6*D.radius*s := by
  have hp := D.alpha_pos
  refine ((hx.combine hv hs).upper (by positivity) x y).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith)
    (by positivity : (0:ℝ) ≤ D.radius)]

omit [FiniteDimensional ℝ E] in
lemma Outer.hit (hx : D.Outer X s) (hv : D.Middle v s) (hs : 0 ≤ s) (h₁ : s ≤ 1)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (U : Spin E) (arc : ShortArc H z R (2*(C+R)) s n)
    {b : E} {w : W A m} {i : Fin n} (hw : ‖X (D.joins v w) + U (arc.g i z) - b‖ ≤ C*s^2)
    (y : W A m) :
    ‖X (D.joins v y)-(b-U z)‖ ≤ (6*D.radius+C+2*R)*s := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X (D.joins v w)) _).trans
    ((add_le_add (hx.within hv hs h₁ _ _) ?_).trans_eq (show 6*D.radius*s+(C*s+2*R*s)=_ by ring))
  rw [show X (D.joins v w)-(b-U z) = (X (D.joins v w)+U (arc.g i z)-b) -
    (U (arc.g i z)-U z) by abel]
  exact (norm_sub_le _ _).trans (add_le_add
    (hw.trans (mul_le_mul_of_nonneg_left (by nlinarith : s^2 ≤ s) hC)) (arc.width U hR hs h₁ i))

def aperture (D : SIFS A E) (C R : ℝ) := (2*(6*D.radius+C+2*R)+2*D.radius)/D.alpha
def slit (D : SIFS A E) (C R : ℝ) := (2*(C+R)+4*D.radius)/(D.alpha*D.alpha)

omit [FiniteDimensional ℝ E] in
lemma Outer.wide (hx : D.Outer X s) (hs : 0 ≤ s) (h₁ : s ≤ 1)
    {G : W A m → Prop} (hg : Narrow (D.law m) D.B G (D.aperture C R*s) P) :
    Narrow (D.law m) X G ((6*D.radius+C+2*R)*s) P := by
  refine Scene.narrow hx D.alpha_pos ?_ hg
  rw [aperture,←mul_assoc D.alpha,mul_div_cancel₀ _ D.alpha_pos.ne']
  linarith only [mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith)
    (by positivity : (0:ℝ) ≤ D.radius)]

lemma Outer.sliver (hx : D.Outer X s) (hv : D.Middle v s)
    (hs : 0 < s) {e : E} (he : e ≠ 0)
    (hg : ∀ V ∈ lines E, ∃ G : W A m → Prop,
      pct (D.law m) (fun w => ¬ G w) ≤ η ∧ Narrow (D.law m) (D.shadowB V) G (D.slit C R*s) M) :
    ∃ G : W A m → Prop, pct (D.law m) (fun w => ¬ G w) ≤ η ∧
      Narrow (D.law m) (fun w => shadow (line e) (X (D.joins v w))) G (C*s^2+s^2*R) M := by
  have hp := D.alpha_pos
  refine (hx.combine hv hs.le).transverse (by positivity) ?_ he hg
  rw [slit,show D.alpha*(s*D.alpha)*( (2*(C+R)+4*D.radius)/(D.alpha*D.alpha)*s) =
    (2*(C+R)+4*D.radius)*s^2 by field_simp]
  exact le_of_eq (by ring)

end SIFS

end SimilarityDimension
