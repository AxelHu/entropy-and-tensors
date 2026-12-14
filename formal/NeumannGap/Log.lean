import NeumannGap.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Neumann's logarithmic condition with the natural logarithm. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

private lemma short_log (a b c n : ℕ) (r : ℝ) (hr : 1 ≤ r)
    (hrb : c*r^2 = (b:ℝ)) (hc : 2 ≤ c) (hn : 0 < n)
    (low : a * b + a * c ≤ n + a)
    (exp : (1+r)^c < (n:ℝ)) :
    (a:ℝ) * b * c < (n:ℝ) * Real.log n := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have cr : (2:ℝ) ≤ c := by exact_mod_cast hc
  have r0 : 0 < r := by linarith
  have lh := Real.log_lt_log (by positivity) exp
  rw [Real.log_pow] at lh
  have basic : (a:ℝ) * (b+c-1 : ℝ) ≤ n := by
    have h : (a:ℝ) * b + (a:ℝ) * c ≤ (n:ℝ)+a := by exact_mod_cast low
    linarith
  have comp : (b:ℝ) ≤ ((b:ℝ)+c-1) * (2*r / (r+2)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← hrb]
    have h : 0 ≤ (c:ℝ)*(r-1)^2+(c-2) := by
      exact add_nonneg (by positivity) (by linarith)
    nlinarith only [mul_nonneg r0.le h]
  calc
    _ ≤ (a:ℝ) * (((b:ℝ)+c-1) * (2*r/(r+2))) * c := by gcongr
    _ = (a:ℝ) * ((b:ℝ)+c-1) * (c*(2*r/(r+2))) := by ring
    _ ≤ (n:ℝ) * (c*(2*r/(r+2))) := by gcongr
    _ ≤ (n:ℝ) * (c*Real.log (1+r)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg r0.le) (by positivity)) nr.le
    _ < _ := mul_lt_mul_of_pos_left lh nr

omit [DecidableEq G] in
theorem tight [Nonempty I] [Nonempty J] [Nonempty K] (H : UniqueTriple x y z)
    (ho : card K ≤ card J) (hc : 2 ≤ card K)
    (close : card G < card I * card J + card I * card K) :
    (card I:ℝ) * card J * card K < (card G:ℝ) * Real.log (card G) := by
  classical
  let r := Real.sqrt ((card J:ℝ)/card K)
  have hp : 0 < (card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 1 ≤ r := by
    have h : (1:ℝ) ≤ (card J:ℝ)/card K := by
      rw [le_div_iff₀ hp,one_mul]
      exact_mod_cast ho
    simpa [r] using Real.sqrt_le_sqrt h
  have hrb : card K * r^2 = (card J:ℝ) := by
    rw [show r^2 = _ from Real.sq_sqrt (div_nonneg (Nat.cast_nonneg (card J)) hp.le)]
    field_simp
  exact short_log _ _ _ _ r hr hrb hc Fintype.card_pos (neumann H)
    (exponential H ho hc close r hr hrb)

omit [DecidableEq G] in
theorem strengthened [Nonempty I] [Nonempty J] [Nonempty K] (H : UniqueTriple x y z)
    (hb : 2 ≤ card J) (hc : 2 ≤ card K)
    (large : (card G:ℝ) * Real.log (card G) ≤ (card I:ℝ) * card J * card K) :
    card I * (card J + card K) ≤ card G := by
  by_contra! close
  rw [mul_add] at close
  rcases le_total (card K) (card J) with h|h
  · exact (tight H h hc close).not_ge large
  · rw [add_comm] at close
    apply (tight (flip H) h hb close).not_ge
    rwa [mul_right_comm] at large

omit [DecidableEq G] in
theorem logarithmic [Nonempty I] [Nonempty J] [Nonempty K] (H : UniqueTriple x y z)
    (ha : 2 ≤ card I) (hb : 2 ≤ card J) (hc : 2 ≤ card K)
    (large : (card G:ℝ) * Real.log (card G) ≤ (card I:ℝ) * card J * card K) :
    card I * (card J + card K) ≤ card G ∧
    card J * (card K + card I) ≤ card G ∧
    card K * (card I + card J) ≤ card G :=
  ⟨strengthened H hb hc large, strengthened (rotate H) hc ha (by convert large using 1; ring),
   strengthened (rotate (rotate H)) ha hb (by convert large using 1; ring)⟩

end NeumannGap
