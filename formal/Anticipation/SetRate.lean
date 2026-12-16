import Anticipation.Rates

/-! Exponents for finite ball covers, with arbitrary ambient centres. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Metric

def Low (F : Set ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∃ C : ℝ, 0 < C ∧
  ∀ x ∈ F, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 → ∀ S : Finset ℝ,
  Covers (F ∩ closedBall x R) r S → (R / r)^s ≤ C * S.card

def High (F : Set ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∃ C : ℝ, 0 < C ∧
  ∀ x ∈ F, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 → ∃ S : Finset ℝ,
  Covers (F ∩ closedBall x R) r S ∧ S.card ≤ C * (R / r)^s

theorem all_below {s : ℝ} (hs : 0 ≤ s) (h : s < 1/4) : Low K s := by
  obtain ⟨C,c,hC⟩ := rates_below h
  refine ⟨hs,256^s*C,by positivity,?_⟩
  rintro _ ⟨x,rfl⟩ r R hr hrR hR S hS
  obtain ⟨a,u,v⟩ := approx (hr.trans_le hrR) hR
  obtain ⟨b,w,z⟩ := approx hr (hrR.trans hR)
  have a₁ := Real.rpow_le_rpow (by have := hr.trans_le hrR; positivity) (ratio_bounds hr hrR u v w z).2 hs
  have a₂ : (2:ℝ)^(b-(a+1)-cost (b-(a+1))) ≤ S.card := by
    exact_mod_cast packing (a+1) b x u z hS
  rw [Real.mul_rpow (by norm_num) (by positivity)] at a₁
  rw [mul_assoc]
  exact a₁.trans (mul_le_mul_of_nonneg_left ((hC _).trans
      (mul_le_mul_of_nonneg_left a₂ c.le)) (by positivity))

theorem all_above {s : ℝ} (h : 1/4 < s) : High K s := by
  obtain ⟨C,c,hC⟩ := rates_above h
  have hs : 0 ≤ s := by linarith
  refine ⟨hs,C*256^s,by positivity,?_⟩
  rintro _ ⟨x,rfl⟩ r R hr hrR hR
  obtain ⟨a,u,v⟩ := approx (hr.trans_le hrR) hR
  obtain ⟨b,w,z⟩ := approx hr (hrR.trans hR)
  obtain ⟨S,hS,g⟩ := covering a (b+1) x v w
  have a₁ := Real.rpow_le_rpow (by positivity) (ratio_bounds hr hrR u v w z).1 hs
  have a₂ : (S.card : ℝ) ≤ (2:ℝ)^(b+1-a+cost (b+1-a)) := by exact_mod_cast g
  rw [Real.mul_rpow (by norm_num) (by have := hr.trans_le hrR; positivity)] at a₁
  refine ⟨S,hS,?_⟩
  rw [mul_assoc]
  exact a₂.trans ((hC _).trans (mul_le_mul_of_nonneg_left a₁ c.le))

theorem compatible {F : Set ℝ} (hx : F.Nonempty) {s t : ℝ}
    (a : Low F s) (b : High F t) : s ≤ t := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨_,C,hC,sc⟩ := a
  obtain ⟨_,D,_,dc⟩ := b
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*D)
    (Real.one_lt_rpow (show (1:ℝ)<16 by norm_num) (sub_pos.mpr h))
  have h1 : scale n ≤ scale 0 := smaller (Nat.zero_le _)
  obtain ⟨S,hS,g⟩ := dc x hx _ _ (scale_pos _) h1 scale_zero.le
  have hh := (sc x hx _ _ (scale_pos _) h1 scale_zero.le S hS).trans
    (mul_le_mul_of_nonneg_left g hC.le)
  have he := ratio 0 n
  rw [zero_add] at he
  rw [he,←mul_assoc] at hh
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (s-t),Real.rpow_natCast_mul (by norm_num),
    Real.rpow_sub (by positivity),lt_div_iff₀ (by positivity)] at hn
  exact (not_lt.mpr hh) hn

end Anticipation
