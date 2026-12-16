import Staircase.Void
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Unbounded annulus ratios and explicit failure of every positive lower dimension estimate. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section

/-- The one-ball cover violates every proposed lower power law. -/
theorem lower_fails (s c ε : ℝ) (hs : 0 < s) (hc : 0 < c) (hε : 0 < ε) :
    ∃ z ∈ K, ∃ w ∈ K, ∃ R ρ : ℝ, 0 < ρ ∧ ρ < R ∧ R < ε ∧ R < eu z w ∧
    ∃ P : Finset E, (∀ x ∈ K, eu z x ≤ R → ∃ y ∈ P, eu y x < ρ) ∧
      (P.card : ℝ) < c * (R/ρ)^s := by
  let L := (1/c)^(s⁻¹)
  have hL : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨z,hz,w,hw,R,ρ,hρ,hlt,hc',hw',hr,h⟩ := annulus L ε hL hε
  refine ⟨z,hz,w,hw,R,ρ,hρ,hlt,hc',hw',{z},?_,?_⟩
  · exact fun x hx he => ⟨z,Finset.mem_singleton_self _,h x hx he⟩
  · have hd := Real.rpow_lt_rpow hL.le ((lt_div_iff₀ hρ).mpr hr) hs
    unfold L at hd
    rw [Real.rpow_inv_rpow (by positivity) hs.ne'] at hd
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hd

/-- In particular, there is no uniform annulus constant. -/
theorem not_uniform (C ε : ℝ) (hc : 0 < C) (hε : 0 < ε) :
    ∃ z ∈ K, ∃ w ∈ K, ∃ R : ℝ, 0 < R ∧ R < ε ∧ R < eu z w ∧
      ∀ x ∈ K, eu z x ≤ R → eu z x < C * R := by
  obtain ⟨z,hz,w,hw,R,ρ,hρ,hlt,hr,he,hc',h⟩ := annulus C⁻¹ ε (by positivity) hε
  refine ⟨z,hz,w,hw,R,hρ.trans hlt,hr,he,?_⟩
  intro x hx ha
  exact (h x hx ha).trans ((inv_mul_lt_iff₀ hc).mp hc')

theorem regular_maps :
    ∀ f ∈ ({F,G} : Set (E → E)), ContDiff ℝ 1 f ∧
      LipschitzWith 1 (fderiv ℝ f) ∧
      (∀ x y, eu x y ≤ 16384 * eu (f x) (f y) ∧ eu (f x) (f y) ≤ eu x y / 4) ∧
      ∀ x y v, eu (fderiv ℝ f x v) (fderiv ℝ f y v) ≤ 2 * eu x y * eu v 0 := by
  intro f hf
  have he : f = F ∨ f = G := hf
  rcases he with rfl|rfl
  · exact ⟨F_regular.1,F_regular.2,eu_bounds F F_contract F_reverse,eu_holder F_regular.2⟩
  · exact ⟨G_regular.1,G_regular.2,eu_bounds G G_contract G_reverse,eu_holder G_regular.2⟩
end

end Staircase
