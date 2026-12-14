import SlidingPencil.Glue
import MixedSubstitution.Budget
import MixedSubstitution.Slot

/-! A five-fourths power, using the primary gluing argument of SlidingPencil.LogFree. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

lemma build_slot [Finite X] (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) :
    SlotBudget p U := by
  intro v m hv hm
  obtain ⟨I, cI, eI⟩ := slot_tight hp hX U hv hm
  refine ⟨I, cI, ?_⟩
  intro t ht ht' x hx
  obtain ⟨near, xs, xg, e, k, n, a, ha, y, z, ky, g⟩ := eI t ht ht' x hx
  exact ⟨near, xs, xg, e, k, n, a, ha, y, ky, z, g⟩

def mixed_price (s : ℝ) := 5000 * (s / Real.log 2) ^ (1/4:ℝ) * s

lemma mixed_price_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : mixed_price s ≤ mixed_price t :=
  mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg hs (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
      (div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le) (by norm_num))
    (by norm_num)) h hs (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (div_nonneg (hs.trans h) (Real.log_pos (by norm_num : (1:ℝ)<2)).le) _))

variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

theorem mixed_packed (hz : BoxZero T U V L) : Packed T (mixed_price (size U V L)) := by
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
    exact ⟨⊤,⊤,⊤,by simp only [mixed_price,size,vol_top,sub_self,add_zero,mul_zero,le_refl],
      fun _ x y z _ _ _ => by rw [hz x mem_top y mem_top z mem_top,smul_zero]⟩
  have h₁ := div_nonneg h₀ h₂.le
  have hs : 1 ≤ (size U V L / Real.log 2) ^ (1/4:ℝ) := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ h₂,one_mul]
    exact le_of_not_gt h
  obtain ⟨d,dl,du⟩ := exists_nat_pow_near hs (by norm_num : (1:ℝ)<2)
  let n := Nat.card X * Nat.card Y * Nat.card Z
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos
  have kx : Kills X n := kill_card (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ky : Kills Y n := kill_card (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have kz : Kills Z n := kill_card (dvd_mul_left _ _)
  have c : size U V L ≤ (2:ℝ)^(4*(d+1))*Real.log 2 := by
    rw [←div_le_iff₀ h₂,Nat.mul_comm,pow_mul]
    have h' := pow_le_pow_left₀ (by positivity) du.le 4
    rw [←Real.rpow_mul_natCast h₁] at h'
    norm_num at h'
    exact h'
  have g : Packed T (2500 * (2:ℝ)^(d+1) * size U V L) := by
    refine SlidingPencil.glue_bound.{u,_} W (radius:=(2:ℝ)^(4*(d+1))) (factor:=2500*(2:ℝ)^(d+1))
      (by positivity) (by positivity) ?_ n hn kx ky kz hz c
    intro X Y Z _ _ _ _ _ _ T U V L p hp hX hY hZ hT hB
    rw [←div_le_iff₀ (lg_pos hp),←cod_size] at hB
    have he := pack_cover hp hX hY hZ (all_depths hp hX hY hZ hT
      (build_slot hp hX U) (build_slot hp hY V) hB)
    rw [cod_size,show 2500*(size U V L / Real.log p)*2^(d+1)*Real.log p =
        2500*(2:ℝ)^(d+1)*size U V L by have := lg_pos hp;field_simp] at he
    exact he
  apply g.weaken
  rw [mixed_price,pow_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) h₀

theorem mixed_from_box (hz : BoxZero T U V L) : Paid T (mixed_price (size U V L)) :=
  pay (mixed_packed hz)

theorem mixed_weighted (T : Tri X Y Z W) : Paid T (mixed_price (5 * ar T)) := by
  obtain ⟨U,V,L,hz,c⟩ := zero_box T
  exact pay ((mixed_packed (show BoxZero T U V L from hz)).weaken
    (mixed_price_mono (size_nonneg U V L) c))

end
end MixedSubstitution
