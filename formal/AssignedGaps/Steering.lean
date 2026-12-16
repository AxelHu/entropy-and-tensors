import AssignedGaps.Controls
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Every finite family of controls holds simultaneously on a whole cylinder; arbitrary free symbols are unchanged. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section

def cylinder (D : ℕ → Slot) (n : ℕ) (x : ℝ) : Prop :=
    word D n ≤ (width D n:ℝ)*x ∧ (width D n:ℝ)*x < word D n+1

theorem word_lt (D : ℕ → Slot) (n : ℕ) : word D n < width D n := by
  induction n with
  | zero => simp [word,width]
  | succ n ih =>
    rw [width,word]
    have hd : digit (D n) (word D n) < (D n).radix := (available _ _).choose_spec.1
    have hh := Nat.mul_le_mul_right (D n).radix (show word D n + 1 ≤ width D n by omega)
    rw [Nat.add_mul,one_mul] at hh
    omega

theorem steer_all (D : ℕ → Slot) {n : ℕ} {x : ℝ} (hx : cylinder D n x) :
    0 ≤ x ∧ x < 1 ∧
    ∀ i < n, if (D i).active then ∃ z : ℤ,
       |(D i).bias + (D i).step*((width D (i+1):ℝ)*x)-z| ≤ 2*|(D i).step|
      else ⌊(width D (i+1):ℝ)*x⌋₊ % (D i).radix = (D i).symbol := by
  have hf := prefix_bound D x n hx.1 hx.2
  have h₀ := hf 0 (Nat.zero_le _)
  simp only [word,width,Nat.cast_zero,Nat.cast_one,one_mul,zero_add] at h₀
  refine ⟨h₀.1,h₀.2,?_⟩
  intro i hi
  have hu := hf (i+1) hi
  have hg : purpose (D i) (word D i) (digit (D i) (word D i)) := (available _ _).choose_spec
  have hh := hg.2
  split
  next h =>
    rw [if_pos h] at hh
    obtain ⟨z,hz⟩ := hh
    have he : |(width D (i+1):ℝ)*x - word D (i+1)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hq := hz _ he
    have hw : word D (i+1) = word D i*(D i).radix+digit (D i) (word D i) := by rw [word]
    rw [←hw,add_sub_cancel] at hq
    exact ⟨z,hq⟩
  next h =>
    rw [if_neg h] at hh
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hu.1) |>.mpr hu,word,hh]
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (hh ▸ hg.1)]

theorem steering {R : ℕ → ℕ} {active : ℕ → Bool}
    {bias step : ℕ → ℝ} {symbol : ℕ → ℕ}
    (hr : ∀ i, 0 < R i)
    (h : ∀ i, if active i then 2 ≤ |step i| * R i else symbol i < R i) (n : ℕ) :
    ∃ d : ℕ, d < ∏ j ∈ range n,R j ∧
      ∀ x : ℝ, d ≤ (∏ j ∈ range n, (R j:ℝ))*x →
         (∏ j ∈ range n, (R j:ℝ))*x < d+1 →
           0 ≤ x ∧ x < 1 ∧ ∀ i < n, if active i then
             ∃ z : ℤ, |bias i + step i*((∏ j ∈ range (i+1),(R j:ℝ))*x)-z| ≤ 2*|step i|
           else ⌊(∏ j ∈ range (i+1),(R j:ℝ))*x⌋₊ % R i = symbol i := by
  let D (i : ℕ) := Slot.mk (R i) (active i) (bias i) (step i) (symbol i) (hr i) (h i)
  have hw (k : ℕ) : width D k = ∏ j ∈ range k,R j := by
    induction k with
    | zero => simp [width]
    | succ k ih => rw [width,prod_range_succ,ih]
  have he (k : ℕ) : (∏ j ∈ range k, (R j:ℝ)) = width D k := by rw [hw,Nat.cast_prod]
  refine ⟨word D n,hw n ▸ word_lt D n,?_⟩
  intro x
  simp_rw [he]
  intro hl hu
  exact steer_all D (n:=n) ⟨hl,hu⟩
end

end AssignedGaps
