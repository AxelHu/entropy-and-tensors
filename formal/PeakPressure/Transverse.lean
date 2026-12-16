import PeakPressure.Amplify

/-! Existence of the transverse dimension and all estimates needed on the quotient, with arbitrary overlaps. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def transverse (K : Set (ℝ × ℝ)) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ (∃ C : ℝ, 0 ≤ C ∧ profile K d C) ∧
  ∀ e : ℝ, 0 < e → ∃ u : ℝ, 0 ≤ u ∧ d-e ≤ u ∧ ample K u

theorem trans_cover {K : Set (ℝ × ℝ)} {d : ℝ} (h : transverse K d) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ profile K (d+e) C := by
  intro e he
  obtain ⟨C,hc,hp⟩ := h.2.2.1
  exact ⟨C,hc,improve_profile hp hc (by linarith)⟩

namespace Family
variable {L : Family ι} {K : Set (ℝ × ℝ)} {l U t e R r u : ℝ}

theorem proj (cur : L.continues K) (inK : L.closedUnder K)
    (hl : ∀ i, l ≤ L.A i) (hl0 : 0 < l)
    (ha : ∀ i, L.A i ≤ U) (hu : 0 ≤ U)
    (hK : K.Nonempty) (hr : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R) : ∃ d, transverse K d := by
  let r := max 1 (Real.logb 2 (4*(R+1)))
  have h₁ : 1 ≤ r := le_max_left _ _
  have h₂ : 4*(R+1) ≤ dy r := by
    have hm : dy (Real.logb 2 (4*(R+1))) = 4*(R+1) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    exact hm.ge.trans (dy_mono (le_max_right _ _))
  have he : R+1 ≤ dy (r+U) := by
    exact le_trans (by linarith : R+1 ≤ dy r) (dy_mono (by linarith))
  obtain ⟨h₃,h₄,h₅⟩ := rate_profile (by linarith : 0 < r+U) hr he hR hK
  refine ⟨projDim K (r+U),h₃,h₄,h₅,sample_approx hK ?_⟩
  rintro w ⟨_,x,hx,P,hp,hc⟩ t ht hw
  rw [← add_assoc] at hc
  exact amplify hK (by linarith : 0 < x+r+U) hc ht hw
    (stack_data cur inK hl hl0 ha hu hR h₁ (by linarith) hx P hp)

end Family

end PeakPressure
