import PeakPressure.Repeat

/-! Intervals of scales covering the whole tail, with polynomial errors absorbed. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Filter

theorem buffer_scale {e g : ℝ} (he : 0 < e) (hg : 0 < g) (B J : ℝ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℝ, (m:ℝ)*(B+e) ≤ n →
      dy ((m:ℝ)*B) * (((m*k:ℕ):ℝ)*J+1)*dy (-n) < g := by
  filter_upwards [(fade he 1 ((k:ℝ)*J)).eventually_lt_const hg] with m hm
  intro n hn
  have hv := dy_mono (neg_le_neg hn)
  have h0 : 0 ≤ ((m*k:ℕ):ℝ)*J+1 ∨ ((m*k:ℕ):ℝ)*J+1 ≤ 0 := le_total _ _
  rcases h0 with h0|h0
  · refine (mul_le_mul_of_nonneg_left hv (mul_nonneg (dy_pos _).le h0)).trans_lt ?_
    rw [show -((m:ℝ)*(B+e)) = (m:ℝ)*(-e)+ -((m:ℝ)*B) by ring,dy_add,dy_repeat m (-e)]
    have hid := dy_scale ((m:ℝ)*B) (-((m:ℝ)*B))
    rw [add_neg_cancel,dy_zero] at hid
    rw [Nat.cast_mul]
    refine lt_of_eq_of_lt ?_ hm
    calc
      _ = (1+(m:ℝ)*(k*J))*1*(dy (-e))^m*(dy ((m:ℝ)*B)*dy (-((m:ℝ)*B))) := by ring
      _ = _ := by rw [hid,mul_one]
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (dy_pos _).le h0) (dy_pos _).le).trans_lt hg

theorem pay_scale {t L G : ℝ} (ht : 0 ≤ t) (he : t*L < G) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℝ, n ≤ ((m:ℝ)+1)*L →
      dy (t*n)*((m:ℝ)*k+1) ≤ dy ((m:ℝ)*G) := by
  filter_upwards [(fade (sub_pos.mpr he) (dy (t*L)) k).eventually_lt_const zero_lt_one] with m hm
  intro n hn
  have h1 := dy_mono (mul_le_mul_of_nonneg_left hn ht)
  refine (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (m:ℝ)*k+1)).trans ?_
  have e : t*(((m:ℝ)+1)*L) = (m:ℝ)*G + t*L + (m:ℝ)*(-(G-t*L)) := by ring
  rw [e,dy_add,dy_add,dy_repeat m (-(G-t*L))]
  calc
    _ = dy ((m:ℝ)*G)*((1+(m:ℝ)*k)*dy (t*L)*dy (-(G-t*L))^m) := by ring
    _ ≤ _ := mul_le_of_le_one_right (dy_pos _).le hm.le

theorem strip_scale {e A B : ℝ} (he : 0 < e) (hab : A ≤ B) (H T : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℝ, (m:ℝ)*(B+e) ≤ n →
      T ≤ n-(m:ℝ)*A-H ∧ (m:ℝ)*(B-A) ≤ n-(m:ℝ)*A-H := by
  obtain ⟨m₀,h₀⟩ := exists_nat_ge ((H+max 0 T)/e)
  filter_upwards [eventually_ge_atTop m₀] with m hm
  intro n hn
  have he' := (div_le_iff₀ he).mp (h₀.trans (Nat.cast_le.mpr hm))
  have h' := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α:=ℝ) m)
  constructor <;> linarith [le_max_left (0:ℝ) T,le_max_right (0:ℝ) T]

theorem tail_bands {L : ℝ} (hl : 0 < L) {P : ℝ → Prop}
    (h : ∀ᶠ m : ℕ in atTop, ∀ n : ℝ, (m:ℝ)*L ≤ n → n ≤ ((m:ℝ)+1)*L → P n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  obtain ⟨N,hN⟩ := exists_nat_ge ((m:ℝ)*L)
  refine ⟨N,?_⟩
  intro n hn
  have ht := (le_div_iff₀ hl).mpr (hN.trans (Nat.cast_le.mpr hn))
  exact hm _ (Nat.le_floor ht) n ((le_div_iff₀ hl).mp (Nat.floor_le (by positivity)))
    ((div_le_iff₀ hl).mp (Nat.lt_floor_add_one _).le)

end PeakPressure
