import SlidingPencil.Glue
import SlidingPencil.SquareRoot

/-! A four-thirds power, with no logarithmic loss. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def exchange_price (s : ℝ) := 864 * (s / Real.log 2) ^ (1/3:ℝ) * s

lemma exchange_price_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : exchange_price s ≤ exchange_price t :=
  mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hs (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
      (div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le) (by norm_num))
    (by norm_num)) h hs (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (div_nonneg (hs.trans h) (Real.log_pos (by norm_num : (1:ℝ)<2)).le) _))

variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

theorem exchange_packed (hz : BoxZero T U V L) : Packed T (exchange_price (size U V L)) := by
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
    exact ⟨⊤,⊤,⊤,by simp only [exchange_price,size,vol_top,sub_self,add_zero,mul_zero,le_refl],
      fun _ x y z _ _ _ => by rw [hz x mem_top y mem_top z mem_top,smul_zero]⟩
  have h₁ := div_nonneg h₀ h₂.le
  have hs : 1 ≤ (size U V L / Real.log 2) ^ (1/3:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ h₂,one_mul]
    exact le_of_not_gt h
  obtain ⟨d,dl,du⟩ := exists_nat_pow_near hs (by norm_num : (1:ℝ)<2)
  let n := Nat.card X * Nat.card Y * Nat.card Z
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos
  have kx : Kills X n := kill_card (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ky : Kills Y n := kill_card (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have kz : Kills Z n := kill_card (dvd_mul_left _ _)
  have c : size U V L ≤ (2:ℝ)^(3*(d+1))*Real.log 2 := by
    rw [←div_le_iff₀ h₂,Nat.mul_comm,pow_mul]
    have h' := pow_le_pow_left₀ (by positivity) du.le 3
    rw [←Real.rpow_mul_natCast h₁] at h'
    norm_num at h'
    exact h'
  have g : Packed T (432 * (2:ℝ)^(d+1) * size U V L) := by
    refine glue_bound.{u,_} W (radius:=(2:ℝ)^(3*(d+1))) (factor:=432*(2:ℝ)^(d+1))
      (by positivity) (by positivity) ?_ n hn kx ky kz hz c
    intro X Y Z _ _ _ _ _ _ T U V L p hp hX hY hZ hT hB
    rw [←div_le_iff₀ (lg_pos hp),←cod_size] at hB
    have he := pack_cover hp hX hY hZ (square_root hp hX hY hZ hT hB)
    rw [cod_size,show 432*(size U V L / Real.log p)*2^(d+1)*Real.log p =
        432*(2:ℝ)^(d+1)*size U V L by have := lg_pos hp;field_simp] at he
    exact he
  apply g.weaken
  rw [exchange_price,pow_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) h₀

theorem exchange_from_box (hz : BoxZero T U V L) : Paid T (exchange_price (size U V L)) :=
  pay (exchange_packed hz)

theorem exchange_weighted (T : Tri X Y Z W) : Paid T (exchange_price (5 * ar T)) := by
  obtain ⟨U,V,L,hz,c⟩ := zero_box T
  exact pay ((exchange_packed (show BoxZero T U V L from hz)).weaken
    (exchange_price_mono (size_nonneg U V L) c))

#print axioms exchange_from_box
#print axioms exchange_weighted
end
end SlidingPencil
