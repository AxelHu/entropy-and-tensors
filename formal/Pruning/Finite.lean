import Pruning.Witness

/-! Deterministic simultaneous thinning with a marked energy guarantee. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

variable {I X J S : Type} [Fintype I] [Fintype X] [Fintype S] [DecidableEq I]

theorem finite_energy (U : List J) (D : J → List (X → I)) (b k : J → ℕ) (a : J → ℝ)
    (hA : ∀ j, 0 < a j ∧ a j < 1) (hc : ∀ j, (b j : ℝ)^(a j) ≤ k j)
    (μ : X → ℝ) (hp : ∀ x, 0 ≤ μ x) (hu : mass μ univ = 1)
    (h : ∀ l j r, U = l ++ j::r → ∀ ν, Good μ ν →
      (∀ i ∈ l, profile (k i) (D i) ν) → profile (b j) (D j) ν)
    (w : X → S → ℝ) (hw : ∀ x i, 0 ≤ w x i) (Y : X → S → Finset X) :
    ∃ ν, Good μ ν ∧ mass ν univ = 1 ∧
      (∀ j ∈ U, profile (k j) (D j) ν) ∧
      (U.map a).prod * energy w Y ν ≤ cost w Y μ (U.map a).prod := by
  let T : J → Plan X I := fun j => ⟨D j,b j,k j,a j,(hA j).1,(hA j).2,hc j⟩
  obtain ⟨L,hL,wL⟩ := cascade hp (U.map T) (adapt hp h)
  obtain ⟨v,hv,hP,hm,he⟩ := select_energy hL hp hu wL hw Y
  let ν := fun x => v x / mass v univ
  have hh : Good v ν := fun x => ⟨div_nonneg (hv x).1 hm.le,fun e => by simp [ν,e]⟩
  refine ⟨ν,hv.trans hh,?_,?_,?_⟩
  · unfold ν
    rw [show mass (fun x => v x/mass v univ) univ = mass v univ / mass v univ
      by simp only [mass,sum_div],div_self hm.ne']
  · intro j hj
    refine (profile_iff (fun x => (hh x).1) _).mpr ?_
    exact width_mono (hP (T j) (List.mem_map_of_mem hj)) (fun x => (hv x).1) hh
  · have er : rate (U.map T) = (U.map a).prod := by rw [rate,List.map_map];rfl
    unfold ν
    rw [← er,energy_scale,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hm)]
    exact he

end Pruning
