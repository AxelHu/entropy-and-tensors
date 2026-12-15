import PlaneDiameter.Speed

/-! Moving the shape parameter by linear interpolation. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def ends (a b : ℝ) : Bool → ℝ := fun i => if i then b else a
def split (t : ℝ) : Bool → ℝ := ends (1-t) t

lemma split_sum (a b : ℝ) : ∑ i, ends a b i = a+b := by
  simp [ends,add_comm]

lemma split_law {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : Law (split t) := by
  refine ⟨fun i => ?_,?_⟩
  · cases i
    · exact sub_nonneg.mpr h.2
    · exact h.1
  · rw [split,split_sum]
    ring

lemma end_mean (a b t : ℝ) : avg (split t) (ends a b) = (1-t)*a+t*b := by
  simp [avg,split,ends,add_comm]

lemma bracket {x a b : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ w : Bool → ℝ, Law w ∧ avg w (ends a b) = x := by
  have hp := sub_pos.mpr hab
  refine ⟨split ((x-a)/(b-a)),split_law ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,?_⟩,?_⟩
  · exact (div_le_one hp).mpr (sub_le_sub_right hx.2 a)
  · rw [end_mean]
    field_simp
    ring

lemma affine_mean {w : κ → ℝ} (hw : Law w) (f : κ → ℝ) (A c : ℝ) :
    avg w (fun i => A-c*f i) = A-c*avg w f := by
  simp only [avg,mul_sub,sum_sub_distrib,mul_left_comm (w _),← sum_mul,← mul_sum,hw.sum,one_mul]

lemma phase_bracket {k : Param} {θ a b M c : ℝ}
    (hk : Triangle k) (ha : 0 ≤ a) (hb : b ≤ π)
    (hab : a < b) (hx : θ ∈ Icc a b)
    (h1 : Limit (trace k a) (M-c*a))
    (h2 : Limit (trace k b) (M-c*b)) :
    Limit (trace k θ) (M-c*θ+2/5*((θ-a)*(b-θ))) := by
  obtain ⟨w,hw,h⟩ := bracket hab hx
  have hJ (i : Bool) : ends a b i ∈ Icc a b := by
    cases i
    · exact ⟨le_rfl,hab.le⟩
    · exact ⟨hab.le,le_rfl⟩
  have H : Common (trace k θ) (fun i => trace k (ends a b i)) w
      (1/5*((θ-a)*(b-θ))) := by
    intro z hz
    obtain ⟨v,f,hf,hv⟩ := trace_move (beta_ok ⟨ha.trans hx.1,hx.2.trans hb⟩) hk hz
    refine ⟨fun i => f (ends a b i),fun i => hf _,?_⟩
    exact (tangent_mean hw h z v _ (C:=1/5)
      (fun i => hv _ (beta_ok ⟨ha.trans (hJ i).1,(hJ i).2.trans hb⟩))).trans
      (mul_le_mul_of_nonneg_left (popoviciu hw h hJ) (by norm_num))
  have hy (i : Bool) : Limit (trace k (ends a b i)) (M-c*ends a b i) := by
    cases i
    · exact h1
    · exact h2
  intro J _ p hp f hf
  refine (common_bound (M:=fun i => M-c*ends a b i) hw H hy p hp f hf).trans ?_
  rw [affine_mean hw,h]
  exact le_of_eq (by ring)
