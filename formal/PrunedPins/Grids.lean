import PrunedPins.Prune

/-! Small rational grids in the Euclidean plane. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

open Filter Topology
noncomputable section
abbrev Pair := ℕ × ℕ

def Q (n : ℕ) : ℝ := (B:ℝ)^n
theorem qcast (n : ℕ) : ((B^n : ℕ):ℝ) = Q n := by simp [Q]
theorem qp (n : ℕ) : 0 < Q n := pow_pos b_pos n
theorem qo (n : ℕ) : 1 ≤ Q n := one_le_pow₀ b_gt.le
theorem qmono {m n : ℕ} (h : m ≤ n) : Q m ≤ Q n := pow_le_pow_right₀ b_gt.le h
theorem qinf : Tendsto Q atTop atTop := tendsto_pow_atTop_atTop_of_one_lt b_gt
theorem qadd (n m : ℕ) : Q (n+m) = Q n * Q m := pow_add (B:ℝ) n m

def grid (n : ℕ) := range (B^n) ×ˢ range (B^n)
def pt (n : ℕ) (u : Pair) : Plane := !₂[(u.1:ℝ)/(Q n)^3, (u.2:ℝ)/(Q n)^3]
@[simp] theorem pt0 (n : ℕ) (u : Pair) : pt n u 0 = u.1/(Q n)^3 := rfl
@[simp] theorem pt1 (n : ℕ) (u : Pair) : pt n u 1 = u.2/(Q n)^3 := rfl

theorem sqdist (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs,
    Real.sq_sqrt (by positivity)]

theorem all_coords {n : ℕ} {u : Pair} (h : u ∈ grid n) (i : Fin 2) :
    0 ≤ pt n u i ∧ pt n u i ≤ 1/(Q n)^2 := by
  have d := qp n
  have hh {a : ℕ} (ha : a ∈ range (B^n)) : (a:ℝ)/(Q n)^3 ≤ 1/(Q n)^2 := by
    have e : (a:ℝ) ≤ Q n := by
      rw [← qcast]
      exact_mod_cast (mem_range.mp ha).le
    field_simp; exact e
  obtain ⟨l,r⟩ := mem_product.mp h
  rcases i with ⟨_|(_|k),hi⟩
  · change 0 ≤ pt n u 0 ∧ pt n u 0 ≤ _
    rw [pt0]; exact ⟨by positivity,hh l⟩
  · change 0 ≤ pt n u 1 ∧ pt n u 1 ≤ _
    rw [pt1]; exact ⟨by positivity,hh r⟩
  · omega

theorem pt_small {n : ℕ} {u : Pair} (h : u ∈ grid n) :
    dist (pt n u) 0 ≤ 2/(Q n)^2 := by
  have d := qp n
  have aux (i : Fin 2) : (pt n u i)^2 ≤ (1/(Q n)^2)^2 :=
    pow_le_pow_left₀ (all_coords h i).1 (all_coords h i).2 _
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  simp only [Real.dist_eq,PiLp.zero_apply,sub_zero,sq_abs]
  rw [show 2/(Q n)^2 = 2*(1/(Q n)^2) by ring]
  nlinarith [aux 0,aux 1]

theorem pt_sep (n : ℕ) {u v : Pair} (h : u ≠ v) :
    1/(Q n)^3 ≤ dist (pt n u) (pt n v) := by
  have d := qp n
  have hh {a b : ℕ} (e : a ≠ b) :
      1/(Q n)^3 ≤ dist ((a:ℝ)/(Q n)^3) ((b:ℝ)/(Q n)^3) := by
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (pow_pos d 3)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rcases lt_or_gt_of_ne e with e|e
    · have m : (a:ℝ)+1 ≤ b := by exact_mod_cast e
      linarith [neg_le_abs ((a:ℝ)-b)]
    · have m : (b:ℝ)+1 ≤ a := by exact_mod_cast e
      linarith [le_abs_self ((a:ℝ)-b)]
  by_cases f : u.1 = v.1
  · exact le_trans (hh (show u.2 ≠ v.2 from fun e => h (Prod.ext f e)))
      (PiLp.dist_apply_le (pt n u) (pt n v) 1)
  · exact le_trans (hh f) (PiLp.dist_apply_le (pt n u) (pt n v) 0)

end
end PrunedPins
