import AssignedGaps.Tail

/-! Turning separated runs of seed points into candidate slots, after deleting the tail. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

/-- A seed opens a window of length R. Reject collisions on either clock. -/
def field (B T U : Times) (R q : ℤ) : Times := {x |
  (∃ t ∈ B, t ≤ x ∧ x < t+R) ∧ x ∉ T ∧ x-q ∉ U ∧ x-q-1 ∉ U ∧ x-q+1 ∉ U}

theorem field_window {B T U : Times} {R q t : ℤ}
    (hR : 0 < R) (hT : Spaced T R) (hU : Spaced U R) (ht : t ∈ B) :
    (R:ℝ)-4 ≤ count (field B T U R q) t (t+R) := by
  have h' : (R:ℝ) ≤ count (field B T U R q) t (t+R) + count T t (t+R) +
      count (move U (-q)) t (t+R) + count (move U (-q-1)) t (t+R) +
      count (move U (-q+1)) t (t+R) := by
    calc (R:ℝ)
      _ = ∑ _x ∈ Ico t (t+R), (1:ℝ) := by
        rw [sum_const,nsmul_eq_mul,mul_one,card_len (by omega : t ≤ t+R)];push_cast;ring
      _ ≤ _ := by
        unfold count; simp_rw [← sum_add_distrib]
        apply sum_le_sum;intro x hx
        obtain ⟨a,b⟩ := mem_Ico.mp hx
        have h₀ := hit_nn (field B T U R q) x
        have h₁ := hit_nn T x
        have h₂ := hit_nn (move U (-q)) x
        have h₃ := hit_nn (move U (-q-1)) x
        have h₄ := hit_nn (move U (-q+1)) x
        by_cases ha : x ∈ T
        · rw [hit_yes ha];linarith
        by_cases hb : x ∈ move U (-q)
        · rw [hit_yes hb];linarith
        by_cases hc : x ∈ move U (-q-1)
        · rw [hit_yes hc];linarith
        by_cases hd : x ∈ move U (-q+1)
        · rw [hit_yes hd];linarith
        have hf : x ∈ field B T U R q :=
          ⟨⟨t,ht,a,b⟩,ha,by simpa only [shift_mem,sub_eq_add_neg] using hb,
            by simpa only [shift_mem,sub_eq_add_neg,add_assoc] using hc,
            by simpa only [shift_mem,sub_eq_add_neg,add_assoc] using hd⟩
        rw [hit_yes hf];linarith
  rw [cnt_move,cnt_move,cnt_move] at h'
  have hu (z : ℤ) : count U (t+z) (t+R+z) ≤ 1 := hU.window (by omega)
  linarith [hT.window (a:=t) (b:=t+R) (by omega),hu (-q),hu (-q-1),hu (-q+1)]

theorem harvest {B T U : Times} {R q : ℤ}
    (hR : 0 < R) (hT : Spaced T R) (hU : Spaced U R)
    {a b : ℤ} (hab : a ≤ b) :
    ((R:ℝ)-4)*count B a b ≤ R*(count (field B T U R q) a b + R) := by
  let F := field B T U R q
  calc ((R:ℝ)-4)*count B a b
     _ ≤ ∑ x ∈ Ico a b, count F (x+0) (x+R) := by
       unfold count at *
       rw [mul_sum]; apply sum_le_sum;intro x _
       by_cases hx : x ∈ B
       · rw [hit_yes hx,mul_one,add_zero]
         exact field_window hR hT hU hx
       · rw [hit_no hx,mul_zero];apply cnt_nn
     _ = ∑ i ∈ Ico 0 R, count F (a+i) (b+i) := count_swap F a b 0 R
     _ ≤ ∑ _ ∈ Ico 0 R, (count F a b + R) := by
       apply sum_le_sum;intro i hi
       simp only [mem_Ico] at hi
       have hl : count F b (b+R) ≤ (R:ℝ) := by
         have := cnt_le F (show b ≤ b+R by omega);push_cast at this;linarith
       have hh : count F (a+i) (b+i) ≤ count F a (b+R) :=
          cnt_sub (by omega) (by omega)
       rw [← cnt_add F hab (by omega : b ≤ b+R)] at hh
       linarith
     _ = _ := by rw [sum_const,nsmul_eq_mul,card_len hR.le];push_cast;unfold F;ring

/-- Discrepancy depends only on the period and number of deleted slots, not on shifts. -/
theorem fill_head {B T U : Times} {R q : ℤ} {r P : ℝ}
    (hR : 4 < R) (hT : Spaced T R) (hU : Spaced U R) (hr : 0 ≤ r)
    (hB : ∀ a b : ℤ, a ≤ b →
      (r*R/((R:ℝ)-4))*(b-(a:ℝ))-P ≤ count B a b) (hP : 0 ≤ P) :
    ∃ S : Times, S ⊆ field B T U R q ∧ Fits S r (P+R+1) := by
  have h₀ : 0 < R := by omega
  have h₁ : 0 < (R:ℝ) := by exact_mod_cast h₀
  have h₂ : 0 < (R:ℝ)-4 := sub_pos.mpr (by exact_mod_cast hR)
  suffices hs : ∀ a b : ℤ, a ≤ b →
      r*(b-(a:ℝ))-(P+R) ≤ count (field B T U R q) a b/(1:ℤ) by
    obtain ⟨S,hS,hf,_⟩ := thin (by decide : (1:ℤ) ≤ 1) hr hs
    exact ⟨S,hS,hf⟩
  intro a b hab
  rw [Int.cast_one,div_one]
  have hh := harvest (B:=B) (q:=q) h₀ hT hU hab
  have hu := (mul_le_mul_of_nonneg_left (hB a b hab) h₂.le).trans hh
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ h₂.ne'] at hu
  apply (mul_le_mul_iff_right₀ h₁).mp
  linarith
end

end AssignedGaps
