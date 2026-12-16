import PeakPressure.Price

/-! The subprobability constraint is exactly the universal Shannon inequality (bits). -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Real
variable [Fintype ι]

structure Law (ι : Type*) [Fintype ι] where
  p : ι → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1

namespace Law

def avg (p : Law ι) (P : ι → ℝ) := ∑ i, p.p i * P i

def entropy (p : Law ι) : ℝ := -(∑ i, p.p i * log (p.p i))/log 2

theorem avg_pos (p : Law ι) {P : ι → ℝ} (hp : ∀ i, 0 < P i) :
    0 < p.avg P := by
  have h : ∃ i, 0 < p.p i := by
    by_contra! hz
    have hh : ∑ i, p.p i ≤ 0 := sum_nonpos fun i _ => hz i
    linarith [p.mass]
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun j _ => mul_nonneg (p.pos _) (hp j).le)
    ⟨i,mem_univ i,mul_pos hi (hp i)⟩

theorem avg_front (p : Law ι) (a b : ι → ℝ) (s : ℝ) :
    p.avg (front a b s) = if 1 ≤ s then (s-1)*p.avg a + p.avg b else s*p.avg b := by
  unfold avg front
  by_cases hs : 1 ≤ s
  · simp only [hs, ↓reduceIte, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [hs, ↓reduceIte, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem avg_back (p : Law ι) (a b : ι → ℝ) (s d : ℝ) :
    p.avg (back a b s d) = d*p.avg a + (s-d)*p.avg b := by
  unfold avg back
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
end Law

theorem bit_pos : 0 < log 2 := log_pos (by norm_num)

theorem letter_gibbs {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    x * (-u) * log 2 - x * log x ≤ dy (-u) - x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simpa using (dy_pos (-u)).le
  have hz := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos (dy_pos (-u)) h)) hx
  rw [log_div (dy_pos _).ne' h.ne', mul_sub x (_ / x), mul_div_cancel₀ _ h.ne'] at hz
  rw [show log (dy (-u)) = -u * log 2 from log_rpow (by norm_num) _] at hz
  linarith

theorem gibbs {P : ι → ℝ} (hp : ∑ i, dy (-P i) ≤ 1) (p : Law ι) :
    p.entropy ≤ p.avg P := by
  have hl := sum_le_sum (s:=univ) (fun i _ => letter_gibbs (p.pos i) (P i))
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, p.mass] at hl
  simp only [mul_neg,sum_neg_distrib] at hl
  rw [Law.entropy, div_le_iff₀ bit_pos, Law.avg]
  linarith

theorem law_test {P : ι → ℝ} :
    (∀ p : Law ι, p.entropy ≤ p.avg P) ↔ ∑ i, dy (-P i) ≤ 1 := by
  refine ⟨fun h => ?_, gibbs⟩
  by_contra! he
  let M := ∑ i, dy (-P i)
  have hm : 0 < M := zero_lt_one.trans he
  let p : Law ι := ⟨fun i => dy (-P i) / M, fun i => (div_pos (dy_pos _) hm).le, by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hm.ne'⟩
  have hs : ∑ i, p.p i * log (p.p i) =
      -(p.avg P) * log 2 - log M := by
    calc
      _ = ∑ i, (-(p.p i * P i) * log 2 - p.p i * log M) := by
        apply sum_congr rfl
        intro i _
        have e : log (p.p i) = -P i * log 2 - log M := by
          change log (dy (-P i) / M) = _
          rw [log_div (dy_pos _).ne' hm.ne']
          exact congrArg (· - log M) (log_rpow (by norm_num) _)
        rw [e]
        ring
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_neg_distrib, p.mass, one_mul, Law.avg]
  have hu := h p
  rw [Law.entropy, div_le_iff₀ bit_pos,hs] at hu
  linarith [log_pos (show 1 < M from he)]

end PeakPressure
