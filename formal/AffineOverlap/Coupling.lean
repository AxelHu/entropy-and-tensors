import AffineOverlap.BallBudget

/-! A coupling supported on common cells, with guarantees for null atoms. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω : Type*} [Fintype Ω] {μ : Law Ω}

structure Pairing (μ : Law Ω) where
  w : Ω → Ω → ℝ
  nn : ∀ x y, 0 ≤ w x y
  rows : ∀ x, ∑ y, w x y = μ.p x
  cols : ∀ y, ∑ x, w x y = μ.p y

namespace Pairing
variable (P : Pairing μ)

def avg (f : Ω → Ω → ℝ) := ∑ x, ∑ y, P.w x y * f x y

lemma left {x y : Ω} (h : 0 < P.w x y) : 0 < μ.p x := by
  rw [← P.rows]
  exact h.trans_le (single_le_sum (fun z _ => P.nn x z) (mem_univ y))

lemma right {x y : Ω} (h : 0 < P.w x y) : 0 < μ.p y := by
  rw [← P.cols]
  exact h.trans_le (single_le_sum (fun z _ => P.nn z y) (mem_univ x))

lemma mono {f g : Ω → Ω → ℝ} (h : ∀ x y, 0 < P.w x y → f x y ≤ g x y) :
    P.avg f ≤ P.avg g := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rcases (P.nn x y).eq_or_lt with he | hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h x y hp) hp.le

lemma add (f g : Ω → Ω → ℝ) :
    P.avg (fun x y => f x y + g x y) = P.avg f + P.avg g := by
  simp [avg,mul_add,sum_add_distrib]

lemma scale (r : ℝ) (f : Ω → Ω → ℝ) :
    P.avg (fun x y => r * f x y) = r * P.avg f := by
  simp only [avg,mul_sum,mul_left_comm r]

lemma sums {J : Type*} (s : Finset J) (f : J → Ω → Ω → ℝ) :
    P.avg (fun x y => ∑ j ∈ s, f j x y) = ∑ j ∈ s, P.avg (f j) := by
  simp only [avg,mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun x _ => sum_comm

lemma first (f : Ω → ℝ) :
    P.avg (fun x _ => f x) = ∑ x, μ.p x * f x := by
  simp [avg,← sum_mul,P.rows]

lemma second (f : Ω → ℝ) :
    P.avg (fun _ y => f y) = ∑ y, μ.p y * f y := by
  rw [avg,sum_comm]
  simp [← sum_mul,P.cols]

@[simp] lemma const (a : ℝ) : P.avg (fun _ _ => a) = a := by
  rw [P.first (fun _ => a)]
  simp [← sum_mul, μ.total]

end Pairing

variable (μ) {K : Type*} (key : Ω → K)

def both (x y : Ω) : ℝ :=
  if key y = key x then μ.p x * μ.p y / μ.mass (cell key x) else 0

lemma both_symm (x y : Ω) : both μ key x y = both μ key y x := by
  by_cases he : key y = key x
  · rw [both, both, if_pos he, if_pos he.symm, cell_eq he, mul_comm]
  · rw [both,both,if_neg he,if_neg (Ne.symm he)]

lemma both_first (x : Ω) : ∑ y, both μ key x y = μ.p x := by
  unfold both
  rw [← sum_filter]
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
  rw [← div_eq_mul_inv]
  change μ.p x * μ.mass (cell key x) / μ.mass (cell key x) = μ.p x
  rcases (μ.nn x).eq_or_lt with he | hp
  · simp [← he]
  exact mul_div_cancel_right₀ _ (hp.trans_le (μ.self_le key x)).ne'

def within : Pairing μ where
  w := both μ key
  nn x y := by
    unfold both
    split
    · exact div_nonneg (mul_nonneg (μ.nn x) (μ.nn y)) (μ.mass_nn _)
    · exact le_rfl
  rows := both_first μ key
  cols y := by
    simp_rw [fun x => both_symm μ key x y]
    exact both_first μ key y

lemma within_cell {x y : Ω} (h : 0 < (within μ key).w x y) : key y = key x := by
  by_contra he
  simp [within,both,he] at h

end AffineOverlap
