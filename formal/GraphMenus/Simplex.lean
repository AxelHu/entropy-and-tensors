import GraphMenus.Jung
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Sharpness for the median versus pair cover. -/
open Finset
noncomputable section
namespace GraphMenus

theorem euclidean_cn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    CN E := by
  intro x y t _ _
  refine ⟨(1-t) • x + t • y, fun u => le_of_eq ?_⟩
  simp only [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    real_inner_smul_left, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

variable {k : ℕ}

def vertex (i : Fin k) : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1

def centre (k : ℕ) := (k : ℝ)⁻¹ • (∑ i : Fin k, vertex i)

theorem simplex_inner (i j : Fin k) :
    inner ℝ (vertex i) (vertex j) = if i = j then 1 else 0 := by
  unfold vertex
  simpa [EuclideanSpace.single] using
    (EuclideanSpace.inner_single_left i (1:ℝ) (EuclideanSpace.single j 1))

theorem simplex_side {i j : Fin k} (h : i ≠ j) :
    dist (vertex i) (vertex j) = √2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (vertex i - vertex j)), norm_sub_sq_real,
    simplex_inner,if_neg h]
  simp [vertex]
  norm_num

theorem centre_inner (i : Fin k) : inner ℝ (vertex i) (centre k) = (k:ℝ)⁻¹ := by
  simp [centre,inner_smul_right,inner_sum,simplex_inner]

theorem centre_sum (h : (0:ℝ) < k) :
    ∑ i : Fin k, (vertex i - centre k) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  unfold centre
  rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul, sub_self]

theorem simplex_radius (hk : 2 ≤ k) (i : Fin k) :
    ‖vertex i - centre k‖ = inflation k * (√2/2) := by
  have h : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have s : ‖centre k‖^2 = (k:ℝ)⁻¹ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold centre
    simp [real_inner_smul_left,sum_inner,centre_inner, mul_inv_cancel₀ h.ne']
  have hs : ‖vertex i - centre k‖^2 = (inflation k*(√2/2))^2 := by
    rw [norm_sub_sq_real, centre_inner,s,mul_pow,div_pow, sq_inflation hk,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp [vertex]
    ring
  have ht : 0 ≤ inflation k * (√2/2) := by unfold inflation; positivity
  rw [← Real.sqrt_sq (norm_nonneg _),hs,Real.sqrt_sq ht]

theorem simplex_median (hk : 2 ≤ k) (y : EuclideanSpace ℝ (Fin k)) :
    inflation k * ((k:ℝ) * (√2/2)) ≤ ∑ i : Fin k, dist y (vertex i) := by
  have h : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let g := inflation k * (√2/2)
  have hg : 0 < g := mul_pos (lt_of_lt_of_le zero_lt_one (one_le_inflation hk)) (by positivity)
  have hp : ∀ i : Fin k,
      g^2 - inner ℝ (vertex i - centre k) (y - centre k) ≤ g * dist y (vertex i) := by
    intro i
    have hc := norm_inner_le_norm (𝕜 := ℝ) (vertex i - centre k) (vertex i - y)
    rw [Real.norm_eq_abs] at hc
    have hi := (le_abs_self _).trans hc
    rw [← sub_sub_sub_cancel_right (vertex i) y (centre k)] at hi
    rw [inner_sub_right, real_inner_self_eq_norm_sq, simplex_radius hk,sub_sub_sub_cancel_right] at hi
    rwa [dist_comm,dist_eq_norm]
  have hs := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [sum_sub_distrib, ← sum_inner, centre_sum h, inner_zero_left, sub_zero,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hs
  apply (mul_le_mul_iff_right₀ hg).mp
  exact le_trans (le_of_eq (by dsimp [g]; ring)) hs

end GraphMenus
