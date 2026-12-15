import GraphMenus.Trim
import Mathlib.Tactic.LinearCombination

/-! Pair estimate, with a price for exceeding the vertex cover
and a deduction when it is slack. -/
open Finset
noncomputable section
namespace GraphMenus.Trim

theorem distance_penalty {a b d : ℝ} (hd : 0 ≤ d) :
    d^2+(rad a+rad b)*slack a b d ≤
    (rad a+rad b)^2+(2*(rad a+rad b)+excess a b d)*excess a b d := by
  have h : a+b ≤ rad a+rad b := add_le_add (le_max_left _ _) (le_max_left _ _)
  unfold slack excess
  rcases le_total (a+b) d with he | he
  · rw [max_eq_right (by linarith : a+b-d ≤ 0),max_eq_left (by linarith : 0 ≤ d-(a+b))]
    have hu : d ≤ rad a+rad b+(d-(a+b)) := by linarith
    nlinarith only [pow_le_pow_left₀ hd hu 2]
  · rw [max_eq_left (by linarith : 0 ≤ a+b-d),max_eq_right (by linarith : d-(a+b) ≤ 0)]
    nlinarith only [mul_le_mul_of_nonneg_left h (add_nonneg (rad_pos a).le (rad_pos b).le),
      mul_le_mul_of_nonneg_left (he.trans h) hd]

theorem pair {a b d : ℝ} (hd : 0 ≤ d) (hs : excess a b d ≤ 4) :
    wt a * (wt b * d^2)+(wt a+wt b)*slack a b d ≤
    rad a*wt b + wt a*rad b + 2 + 80000*excess a b d := by
  have h := mul_le_mul_of_nonneg_left (distance_penalty (a:=a) (b:=b) hd)
    (mul_pos (wt_pos a) (wt_pos b)).le
  have h1 : wt a*wt b*(rad a+rad b)=wt a+wt b := by
    linear_combination (wt b)*(wt_mul a)+(wt a)*(wt_mul b)
  have h2 : wt a*wt b*(rad a+rad b)^2=rad a*wt b+wt a*rad b+2 := by
    linear_combination (rad a+rad b)*h1 + (wt_mul a)+(wt_mul b)
  have h3 : wt a*wt b*(2*(rad a+rad b)+excess a b d) ≤ 80000 := by
    have h4 := mul_le_mul (wt_bound a) (wt_bound b) (wt_pos b).le (by norm_num)
    nlinarith only [h1,wt_bound a,wt_bound b,
      mul_le_mul h4 hs (show 0 ≤ excess a b d from le_max_right _ _) (by norm_num)]
  nlinarith only [h,h2,mul_le_mul_of_nonneg_right h3
    (show 0 ≤ excess a b d from le_max_right _ _),congrArg (· * slack a b d) h1]


theorem pair_defect {u a b d : ℝ} (hu : 1 ≤ u) (hv : u ≤ 101/100)
    (hd : 0 ≤ d) (hs : excess a b d ≤ 4) :
    wt a * (wt b * d^2)+slack a b d/16 ≤
    rad a*wt b + wt a*rad b + 2 + 80000*excess a b d +
      (defect u a+defect u b)/8 := by
  have hl := slack_bound hu hv a b hd
  have hp := pair hd hs
  linarith only [hl,hp,mul_nonneg (add_nonneg (wt_pos a).le (wt_pos b).le)
    (show 0 ≤ slack a b d from le_max_right _ _)]

def q {ι : Type*} [DecidableEq ι] (r : ι → ℝ) (d : ι → ι → ℝ) (i j : ι) :=
  if i = j then (0:ℝ) else slack (r i) (r j) (d i j)
def s {ι : Type*} (r : ι → ℝ) (d : ι → ι → ℝ) (i j : ι) :=
  excess (r i) (r j) (d i j)

def total {ι : Type*} [Fintype ι] (f : ι → ι → ℝ) := (∑ i, ∑ j, f i j) / 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem ordered (r : ι → ℝ) (d : ι → ι → ℝ) {u : ℝ}
    (hu : 1 ≤ u) (hv : u ≤ 101/100) (hd : ∀ i j, 0 ≤ d i j)
    (h0 : ∀ i, d i i = 0) (hs : ∀ i j, s r d i j ≤ 4) (i j : ι) :
    wt (r i)*(wt (r j)*(d i j)^2)+q r d i j/16 + (if i=j then 4 else 0) ≤
    rad (r i)*wt (r j)+wt (r i)*rad (r j) + 2 + 80000*s r d i j +
      (defect u (r i)+defect u (r j))/8 := by
  by_cases h : i = j
  · subst j
    simp only [h0, q, if_true, mul_comm (rad (r i)), wt_mul]
    linarith only [defect_nn hu (r i),show 0 ≤ s r d i i from le_max_right _ _]
  · simp only [q,if_neg h,add_zero]
    exact pair_defect hu hv (hd i j) (hs i j)

theorem sum_bound (r : ι → ℝ) (d : ι → ι → ℝ) {u : ℝ}
    (hu : 1 ≤ u) (hv : u ≤ 101/100) (hd : ∀ i j, 0 ≤ d i j)
    (h0 : ∀ i, d i i = 0) (hs : ∀ i j, s r d i j ≤ 4) :
    (∑ i, wt (r i) * ∑ j, wt (r j)*(d i j)^2)/2 + total (q r d)/16 ≤
    (∑ i, rad (r i)) * (∑ i, wt (r i)) +
    (Fintype.card ι:ℝ)*(Fintype.card ι-2)+80000*total (s r d)+
    Fintype.card ι*(∑ i, defect u (r i))/8 := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => ordered r d hu hv hd h0 hs i j))
  simp only [sum_add_distrib, div_eq_mul_inv, sum_ite_eq, mem_univ, if_true,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul] at h
  unfold total
  linarith only [h]

end GraphMenus.Trim
