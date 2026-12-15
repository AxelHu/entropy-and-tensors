import PolygonStar.Interpolation
import PlanarStar.Circular
/-! Endpoint charges on an arc. The formula extends to zero arcs:
the two opposite contributions at a coincident point cancel. -/
noncomputable section
namespace PolygonStar
open Real PlanarStar
set_option maxHeartbeats 1200000

def along (x y p : ℝ) := x*cos p+y*sin p
def across (x y p : ℝ) := -x*sin p+y*cos p
def testAt (b x y p : ℝ) := b+along x y p
def half (p q : ℝ) := (p+q)/2
def turn (p q : ℝ) := (q-p)/4
def Aterm (b x y p q : ℝ) :=
  tan (turn p q)*(b+cos (2*turn p q)*along x y (half p q))
def Bterm (x y p q : ℝ) :=
  2/(1+tan (turn p q)^2)*across x y (half p q)
def charge (b x y p q : ℝ) (f : ℝ → ℝ) :=
  ((Aterm b x y p q+Bterm x y p q)*f p+(Aterm b x y p q-Bterm x y p q)*f q)/4

lemma left_end (x y p q : ℝ) :
    along x y p = cos (2*turn p q)*along x y (half p q) -
      sin (2*turn p q)*across x y (half p q) ∧
    across x y p = sin (2*turn p q)*along x y (half p q) +
      cos (2*turn p q)*across x y (half p q) := by
  have h := show half p q - 2*turn p q = p by unfold half turn;ring
  unfold along across
  have h₁ := cos_sub (half p q) (2*turn p q)
  have h₂ := sin_sub (half p q) (2*turn p q)
  rw [h] at h₁ h₂; rw [h₁,h₂]; constructor <;> ring

lemma right_end (x y p q : ℝ) :
    along x y q = cos (2*turn p q)*along x y (half p q) +
      sin (2*turn p q)*across x y (half p q) ∧
    across x y q = -sin (2*turn p q)*along x y (half p q) +
      cos (2*turn p q)*across x y (half p q) := by
  have h := show half p q + 2*turn p q = q by unfold half turn;ring
  unfold along across
  have h₁ := cos_add (half p q) (2*turn p q)
  have h₂ := sin_add (half p q) (2*turn p q)
  rw [h] at h₁ h₂; rw [h₁,h₂]; constructor <;> ring

lemma frame (x y p : ℝ) : along x y p ^ 2 + across x y p ^ 2 = x^2+y^2 := by
  unfold along across
  linear_combination (x^2+y^2)*(cos_sq_add_sin_sq p)

lemma acute {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π/4) :
    0 < cos a ∧ 0 ≤ tan a ∧ tan a ≤ 1 ∧ arctan (tan a) = a := by
  have h := pi_pos
  have hl : -(π/2) < a := by linarith
  have hu : a < π/2 := by linarith
  refine ⟨cos_pos_of_mem_Ioo ⟨hl,hu⟩,tan_nonneg_of_nonneg_of_le_pi_div_two ha hu.le,
    ?_,arctan_tan hl hu⟩
  rw [← tan_pi_div_four]
  rcases ha'.eq_or_lt with e|e
  · exact le_of_eq (congrArg tan e)
  · exact (tan_lt_tan_of_nonneg_of_lt_pi_div_two ha (by linarith) e).le

lemma doubles {a : ℝ} (hc : 0 < cos a) :
    cos (2*a) = (1-tan a^2)/(1+tan a^2) ∧ sin (2*a) = 2*tan a/(1+tan a^2) := by
  rw [cos_two_mul,sin_two_mul,tan_eq_sin_div_cos]
  constructor
  · field_simp
    linear_combination 2*cos a^2*(cos_sq_add_sin_sq a)
  · field_simp
    linear_combination sin a*(cos_sq_add_sin_sq a)

lemma fixed_charge (b x y p q : ℝ) :
    charge b x y p q (fun _ => 1) = Aterm b x y p q/2 := by
  unfold charge;ring
end PolygonStar
