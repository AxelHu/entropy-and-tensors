import AdditiveGrowth.Obstruction

/-! Expansion at all resolutions is equivalent to avoiding long approximate progressions. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Set E}

theorem expands.avoids (h : expands Y) : ∃ m : ℕ, avoids Y m (1/4) := by
  obtain ⟨c,hc,C,hC,he⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*C)^c⁻¹)
  refine ⟨m,?_⟩
  by_contra hh
  obtain ⟨A,B,U,s,hs,ha,hb,hBY,hu,h1,h2,h3⟩ := obstruction hh
  have hh' := he A B U s hs (card_pos.mp (by omega)) (card_pos.mp (by omega)) ha hb hBY hu
  rw [h1,h2,Nat.cast_add,Nat.cast_one] at hh'
  have h4 : (2*C) < ((m:ℝ)+1)^c := by
    have hl := Real.rpow_lt_rpow (by positivity : 0 ≤ (2*C)^c⁻¹)
      (show (2*C)^c⁻¹ < (m:ℝ)+1 by linarith) hc
    rwa [Real.rpow_inv_rpow (by positivity) hc.ne'] at hl
  have h5 : (#U:ℝ) ≤ 2*((m:ℝ)+1) := by exact_mod_cast h3
  linarith only [hh',mul_lt_mul_of_pos_left h4 (show 0 < (m:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left h5 hC.le]

theorem criterion [FiniteDimensional ℝ E] (Y : Set E) :
    expands Y ↔ ∃ m : ℕ, ∃ ε > (0:ℝ), avoids Y m ε := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := h.avoids
    exact ⟨m,1/4,by norm_num,hm⟩
  · rintro ⟨m,ε,he,h⟩
    exact h.expands he

end AdditiveGrowth
