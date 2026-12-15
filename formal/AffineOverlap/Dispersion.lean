import AffineOverlap.TailBudget

/-! Bounds for sums of distances and of squared distances, uniform in the length of the path. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

lemma erase_error {a n : ℕ} {A B : ℝ}
    (h : ∀ m, A ≤ B+n*q (a+m)) : A ≤ B := by
  by_contra! hg
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr hg) (by positivity : 0 < (n:ℝ)+1))
      (by norm_num : (1:ℝ)/2 < 1)
  have hq : q (a+m) ≤ q m := by
    rw [q,pow_add]
    exact mul_le_of_le_one_left (q_pos _).le (q_one _)
  have hr : q m * ((n:ℝ)+1) < A-B := (lt_div_iff₀ (by positivity)).mp hm
  nlinarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) n), q_pos m, h m]

variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} (D : Path Ω) (P : ℕ → Pairing μ)

def lengthSum (n : ℕ) := ∑ j ∈ range n, (P j).avg (D.d j)

def squareSum (n : ℕ) := ∑ j ∈ range n, (P j).avg (fun x y => D.d j x y ^ 2)

theorem first_budget (n : ℕ) (h : near D P n) :
    lengthSum D P n ≤ budget 0 * rate μ := by
  refine erase_error (n := n) (a := 0) fun m => ?_
  have hb := bins_budget D P n 0 m h
  refine le_trans ?_ (add_le_add_left hb _)
  rw [lengthSum,show (n:ℝ) * q (0+m) = ∑ _j ∈ range n, q (0+m) by simp,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [←(P j).const (q (0+m)),← (P j).add]
  exact (P j).mono fun x y hp => small_bins 0 m _ (by simpa [q] using h j (mem_range.mp hj) x y hp)

theorem second_budget (n : ℕ) (h : near D P n) :
    squareSum D P n ≤ budget 0 * rate μ := by
  refine le_trans ?_ (first_budget D P n h)
  refine sum_le_sum fun j hj => (P j).mono fun x y hp => ?_
  exact sq_le (D.nn j x y) (h j (mem_range.mp hj) x y hp)

theorem length_trade (a n : ℕ) (h : near D P n) :
    lengthSum D P n ≤ budget a * rate μ + 2^a * squareSum D P n := by
  refine erase_error (n := n) (a := a) fun m => ?_
  rw [add_right_comm]
  have hb := bins_budget D P n a m h
  refine le_trans ?_ (add_le_add_left (add_le_add_left hb _) _)
  rw [lengthSum,squareSum,show (n:ℝ) * q (a+m) = ∑ _j ∈ range n, q (a+m) by simp,
    mul_sum (a := 2^a),← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←(P j).const (q (a+m)),← (P j).add,←(P j).scale,←(P j).add]
  exact (P j).mono fun x y _ => all_bins a m _

end AffineOverlap
