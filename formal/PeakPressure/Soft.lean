import PeakPressure.Cuts

/-! Cost propagation: every prefix contributes at its own shear scale, not at the global maximum. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable (a b : ι → ℝ) (s d : ℝ)

def tilt (w : List ι) := cuts (fun _ z => dy (total b z - total a z)) w

def loadAt (w : List ι) := dy (-depth a b w) * tilt a b w

theorem tilt_cons (i : ι) (w : List ι) :
    tilt a b (i::w) = dy (total b (i::w)-total a (i::w)) + tilt a b w := by
  unfold tilt
  rw [cuts_cons]

theorem load_one (w : List ι) : 1 ≤ loadAt a b w := by
  obtain ⟨v,z,rfl,h⟩ := attain a b w
  have hn : depth a b (v++z) = total b z - total a z := by
    unfold depth
    rw [h,total_app]
    ring
  have h₀ := cut_le (f:=fun _ z => dy (total b z-total a z))
    (fun _ _ => (dy_pos _).le) v z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (dy_pos (-depth a b (v++z))).le)
  rw [dy_scale,hn,neg_add_cancel,dy_zero]

theorem all_cuts (hd : d ≤ 1) (w : List ι) :
    dy (up a b s w+d*depth a b w) * loadAt a b w ≤
      dy (s*clock a b s w) *
        cuts (fun v z => dy (-total (front a b s) v - total (back a b s d) z)) w := by
  unfold loadAt tilt
  rw [← mul_assoc,cuts_mul,cuts_mul,dy_scale]
  refine cuts_le fun v z h => ?_
  subst w
  rw [dy_scale,dy_scale,total_front,total_back]
  apply dy_mono
  have h₁ := mixed_le a b v z
  have h₂ := mul_le_mul_of_nonneg_right (show total a v+total b z-peak a b (v++z) ≤ 0
    by linarith) (sub_nonneg.mpr hd)
  unfold up clock depth
  rw [total_app,total_app]
  split
  · rename_i h
    have h₃ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)
    nlinarith only [h₃,h₂]
  · linarith


end PeakPressure
