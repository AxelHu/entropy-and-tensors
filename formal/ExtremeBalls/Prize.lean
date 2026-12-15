import ExtremeBalls.Bollobas

/-! The integer maximizing (r−s) choose(s+k,k) is explicit. We take the larger maximizer in a tie. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

def prize (r k s : ℕ) := (r-s)*(s+k).choose k

def peak (r k : ℕ) := k*r/(k+1)

def crown (r k : ℕ) := prize r k (peak r k)

lemma peak_le (r k : ℕ) : peak r k ≤ r := by
  rw [peak]
  apply Nat.div_le_of_le_mul
  nlinarith

lemma step_le {r k s : ℕ} (hs : s < r) :
    prize r k s ≤ prize r k (s+1) ↔ s < peak r k := by
  have ht := Nat.choose_mul_succ_eq (s+k) k
  rw [show s+k+1 = s+1+k by omega,show s+1+k-k=s+1 by omega] at ht
  have hp : 0 < (s+k).choose k := Nat.choose_pos (by omega)
  have e1 : (s+1) * prize r k s = (s+k).choose k * ((r-s)*(s+1)) := by
    unfold prize; ring
  have e2 : (s+1) * prize r k (s+1) =
      (s+k).choose k * ((r-(s+1))*(s+1+k)) := by
    calc
      _ = (r-(s+1))*((s+1+k).choose k * (s+1)) := by unfold prize; ring
      _ = _ := by rw [← ht]; ring
  rw [← mul_le_mul_iff_right₀ (Nat.succ_pos s),e1,e2,mul_le_mul_iff_right₀ hp]
  change _ ↔ s+1 ≤ k*r/(k+1)
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]
  zify [hs.le,show s+1≤r from hs]
  constructor <;> intro h <;> nlinarith

lemma step_lt {r k s : ℕ} (hs : s < r) :
    prize r k (s+1) < prize r k s ↔ peak r k ≤ s := by
  rw [← not_le,step_le hs,not_lt]

theorem prize_le {r k s : ℕ} (h : s ≤ r) :
    prize r k s ≤ crown r k := by
  unfold crown
  rcases le_total s (peak r k) with h'|h'
  · exact Nat.decreasingInduction' (P:=fun j => prize r k j ≤ prize r k (peak r k))
      (fun _ hj _ ih => ((step_le (hj.trans_le (peak_le r k))).mpr hj).trans ih) h' le_rfl
  induction s, h' using Nat.le_induction with
  | base => exact le_rfl
  | succ s he ih => exact ((step_lt h).mpr he).le.trans (ih (by omega))

end ExtremeBalls
