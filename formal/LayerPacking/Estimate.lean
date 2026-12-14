import LayerPacking.Split
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Choose the scale from the initial box cost. All logarithms here
are natural; division by log 2 converts to bits. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


def estimate (s : ℝ) := 1536 * (s / Real.log 2) ^ (2/5:ℝ) * s

lemma estimate_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : estimate s ≤ estimate t :=
  mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hs (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
      (div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le) (by norm_num))
    (by norm_num)) h hs (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (div_nonneg (hs.trans h) (Real.log_pos (by norm_num : (1:ℝ)<2)).le) _))

lemma below (U : Submodule ℤ X) [Finite X] : vol U ≤ vol X := by
  simpa only [vol_top] using mono (le_top (a:=U))

lemma kill_card [Finite X] {n : ℕ} (h : Nat.card X ∣ n) : Kills X n := by
  obtain ⟨k,rfl⟩ := h
  intro x
  rw [mul_comm,mul_smul,card_nsmul_eq_zero',smul_zero]


variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

theorem packed_box (hz : BoxZero T U V L) : Packed T (estimate (size U V L)) := by
  have h₀ := size_nonneg U V L
  have h₂ : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h : size U V L < Real.log 2
  · unfold size at h
    have hu : U = ⊤ := by
      by_contra hs; linarith [index_gap U hs,below V,below L]
    have hv : V = ⊤ := by
      by_contra hs; linarith [index_gap V hs,below U,below L]
    have hl : L = ⊤ := by
      by_contra hs; linarith [index_gap L hs,below U,below V]
    subst U V L
    exact ⟨⊤,⊤,⊤,by simp only [estimate,size,vol_top,sub_self,add_zero,mul_zero,le_refl],
      fun _ x y z _ _ _ => by rw [hz x mem_top y mem_top z mem_top,smul_zero]⟩
  have h₁ := div_nonneg h₀ h₂.le
  have hs : 1 ≤ (size U V L / Real.log 2) ^ (1/5:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ h₂,one_mul]
    exact le_of_not_gt h
  obtain ⟨d,dl,du⟩ := exists_nat_pow_near hs (by norm_num : (1:ℝ)<2)
  let n := Nat.card X * Nat.card Y * Nat.card Z
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos
  have kx : Kills X n := kill_card (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ky : Kills Y n := kill_card (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have kz : Kills Z n := kill_card (dvd_mul_left _ _)
  have c : size U V L ≤ (2:ℝ)^(5*(d+1))*Real.log 2 := by
    rw [←div_le_iff₀ h₂,Nat.mul_comm,pow_mul]
    have h' := pow_le_pow_left₀ (by positivity) du.le 5
    rw [←Real.rpow_mul_natCast h₁] at h'
    norm_num at h'
    exact h'
  apply (all_primes n hn (d+1) kx ky kz hz c).weaken
  have h' := pow_le_pow_left₀ (by positivity) dl 2
  rw [←Real.rpow_mul_natCast h₁,←pow_mul,Nat.mul_comm,pow_mul] at h'
  norm_num at h'
  rw [estimate,pow_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) h₀

#print axioms packed_box

end
end LayerPacking
