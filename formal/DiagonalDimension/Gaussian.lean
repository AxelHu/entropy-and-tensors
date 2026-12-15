import DiagonalDimension.Wave

/-! A scale-free bound for rectangular frequency sums by finite geometric series. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

def geom (c : ℝ) := 1 / (1-Real.exp (-c))

lemma geom_pos {c : ℝ} (hc : 0 < c) : 0 < geom c :=
  one_div_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

lemma radial_bound {c : ℝ} (hc : 0 < c) {J : Type*}
    (f : J → ℕ) (T : Finset J) (hi : Set.InjOn f T) :
    ∑ j ∈ T, Real.exp (-c * (f j:ℝ)^2) ≤ geom c := by
  have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := geometric_test _ (Real.exp_pos _).le hlt (T.image f)
  rw [sum_image hi] at h
  refine le_trans (b:=∑ j ∈ T, Real.exp (-c)^f j) (sum_le_sum fun j _ => ?_)
    ((le_div_iff₀ (sub_pos.mpr hlt)).mpr h)
  rw [←Real.exp_nat_mul,mul_comm (f j:ℝ)]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (f j)

lemma band_bound {c : ℝ} (hc : 0 < c) {q : ℕ} (m : Fin q) :
    ∑ n : Fin q, Real.exp (-c * ((m.val:ℝ) - n.val)^2) ≤ 2*geom c := by
  let p (n : Fin q) := n.val ≤ m.val
  rw [←sum_filter_add_sum_filter_not _ p,two_mul]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (radial_bound hc (fun n : Fin q => m.val - n.val)
      (univ.filter p) ?_)
    · refine sum_congr rfl fun n hn => ?_
      rw [Nat.cast_sub (show n.val ≤ m.val from (mem_filter.mp hn).2)]
    · intro x hx y hy e
      have hx' : x.val ≤ m.val := (mem_filter.mp hx).2
      have hy' : y.val ≤ m.val := (mem_filter.mp hy).2
      dsimp at e
      omega
  · refine le_trans (le_of_eq ?_) (radial_bound hc (fun n : Fin q => n.val - m.val)
      (univ.filter fun n => ¬p n) ?_)
    · refine sum_congr rfl fun n hn => ?_
      rw [Nat.cast_sub (le_of_not_ge (show ¬n.val ≤ m.val from (mem_filter.mp hn).2)),
        sub_sq_comm]
    · intro x hx y hy e
      have hx' : ¬x.val ≤ m.val := (mem_filter.mp hx).2
      have hy' : ¬y.val ≤ m.val := (mem_filter.mp hy).2
      dsimp at e
      omega

variable {I : Type*} [Fintype I] (q : I → ℕ)
abbrev Freq (q : I → ℕ) := (i : I) → Fin (q i)

def delta (m n : Freq q) (i : I) : ℝ := (m i).val - ((n i).val:ℝ)

theorem rectangle {c : ℝ} (hc : 0 < c) (m : Freq q) :
    ∑ n : Freq q, Real.exp (-c * ∑ i, delta q m n i ^ 2) ≤
    (2*geom c) ^ Fintype.card I := by
  simp only [mul_sum,Real.exp_sum]
  unfold delta
  rw [←Fintype.prod_sum (fun i (x : Fin (q i)) =>
    Real.exp (-c * ((m i).val - (x.val:ℝ))^2))]
  exact (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (fun i _ => band_bound hc (m i))).trans_eq (by simp)

end DiagonalDimension
