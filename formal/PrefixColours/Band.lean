import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith

/-! The Beatty band. Vertex and colour labels start at one. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

/-- Last short neighbour. -/
def top (i : ℕ) : ℕ := Nat.sqrt (2 * i ^ 2)

/-- Number of older long neighbours. -/
def cut (i : ℕ) : ℕ := top i / 2

lemma le_top (i : ℕ) : i ≤ top i := Nat.le_sqrt'.2 (by omega)
lemma top_mono : Monotone top := by
  intro i j h
  exact Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h _))

lemma cut_mono : Monotone cut := by
  intro i j h
  exact Nat.div_le_div_right (top_mono h)

lemma top_parts (i : ℕ) : top i = 2 * cut i ∨ top i = 2 * cut i + 1 := by
  unfold cut
  omega

lemma cut_lt {i : ℕ} (hi : 0 < i) : cut i < i := by
  have : top i < 2 * i := Nat.sqrt_lt'.2 (by nlinarith)
  unfold cut
  omega

private lemma no_tie {i : ℕ} (hi : 0 < i) (j : ℕ) : j ^ 2 ≠ 2 * i ^ 2 := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    intro h
    have h₁ : i < j := by nlinarith
    have h₂ : j < 2 * i := by nlinarith
    apply ih (j - i) (by omega) (by omega) (2 * i - j)
    have hu : j - i + i = j := by omega
    have hv : 2 * i - j + j = 2 * i := by omega
    nlinarith [congrArg (fun x : ℕ => x ^ 2) hu,
      congrArg (fun x : ℕ => x ^ 2) hv, congrArg (fun x : ℕ => x * i) hu,
      congrArg (fun x : ℕ => x * j) hv]

lemma band_iff {i j : ℕ} (hi : 0 < i) : j ≤ top i ↔ cut j < i := by
  have hc : cut j < i ↔ top j < 2 * i := by unfold cut; omega
  rw [hc]
  unfold top
  rw [Nat.le_sqrt', Nat.sqrt_lt']
  have := no_tie hi j
  constructor
  · intro h
    have := lt_of_le_of_ne h this
    nlinarith
  · intro h
    nlinarith

/-- Short neighbours, with one loop retained exactly at the even tops. -/
def band (i : ℕ) : Finset ℕ :=
  if top i = 2 * cut i then Ioc (cut i) (top i) else (Ioc (cut i) (top i)).erase i

lemma mem_band {i j : ℕ} :
    j ∈ band i ↔ cut i < j ∧ j ≤ top i ∧ (j ≠ i ∨ top i = 2 * cut i) := by
  unfold band
  split <;> simp only [mem_erase, mem_Ioc] <;> grind

lemma band_card {i : ℕ} (hi : 0 < i) : #(band i) = cut i := by
  have hm : i ∈ Ioc (cut i) (top i) := mem_Ioc.mpr ⟨cut_lt hi, le_top i⟩
  have := top_parts i
  unfold band
  split
  · rw [Nat.card_Ioc]
    omega
  · rw [card_erase_of_mem hm, Nat.card_Ioc]
    omega

lemma band_pos {i j : ℕ} (hj : j ∈ band i) : 0 < j :=
  Nat.zero_lt_of_lt (mem_band.mp hj).1

lemma band_source {i j : ℕ} (hj : j ∈ band i) : 0 < i := by
  have ht := (mem_band.mp hj).2.1
  have hp := band_pos hj
  by_contra! h
  have : i = 0 := by omega
  simp [this, top] at ht
  omega

lemma band_symm {i j : ℕ} (hj : j ∈ band i) : i ∈ band j := by
  by_cases h : i = j
  · subst j
    exact hj
  have H := mem_band.mp hj
  exact mem_band.mpr ⟨(band_iff (band_source hj)).mp H.2.1,
    (band_iff (band_pos hj)).mpr H.1, Or.inl h⟩

end PrefixColours
