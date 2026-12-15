import DiagonalDimension.Rates
import DiagonalDimension.Series

/-! Existence of every natural-scale projection rate, and the elementary cut inequalities. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

variable (S : Finset I)
open Filter Topology

def cost := seriesFee I D.radius

lemma cost_nn : 0 ≤ D.cost := seriesFee_nn _ _

lemma F_super (m n : ℕ) : D.F S m + D.F S n ≤ D.F S (m+n) + D.cost := by
  have h : D.F S (m+n) = signal (indep (D.law m) (D.law n))
      (mulSc D.L D.L) (series D.L (D.X S) (D.X S)) := by
    unfold F signal
    rw [←(maps_cat D.μ m n).ce]
    simp only [L_cat,X_cat,series,mulSc]
    rfl
  rw [h]
  exact series_bound _ _ _ _ _ _ D.Lne D.Lne D.Lone (D.X_cap S)

lemma F_sub : Subadditive (fun n => D.cost - D.F S n) := by
  intro m n
  dsimp
  linarith [D.F_super S m n]

lemma F_bdd : BddBelow (Set.range fun n : ℕ => (D.cost - D.F S n) / n) := by
  refine ⟨-D.h,?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases he : n = 0
  · simpa [he,h] using H_ge D.μ id
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he))]
    linarith [D.F_cap S n,D.cost_nn]

def s := -(D.F_sub S).lim

theorem F_limit : Tendsto (fun n : ℕ => D.F S n / n) atTop (𝓝 (D.s S)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat D.cost).sub
    ((D.F_sub S).tendsto_lim (D.F_bdd S))
  simpa only [sub_div,sub_sub_cancel,zero_sub,s] using h

lemma s_nn : 0 ≤ D.s S :=
  ge_of_tendsto' (D.F_limit S) (fun n => div_nonneg (D.F_nn S n) (Nat.cast_nonneg _))

lemma s_exact : D.s S ≤ D.R S :=
  le_of_tendsto_of_tendsto' (D.F_limit S) (D.E_limit S)
    (fun n => div_le_div_of_nonneg_right (D.F_exact S n) (Nat.cast_nonneg _))

lemma s_deletion (T : Finset I) : D.s S ≤ D.s T + ∑ i ∈ S \ T, D.chi i := by
  let c := ((S \ T).card:ℝ)*Real.log (2*D.radius + 3)
  have hg := (D.F_limit T).add ((tendsto_const_div_atTop_nhds_zero_nat c).add
    (tendsto_const_nhds (x:=∑ i ∈ S \ T, D.chi i)))
  rw [zero_add] at hg
  refine le_of_tendsto_of_tendsto (D.F_limit S) hg ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h := div_le_div_of_nonneg_right (D.F_deletion S T n) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [add_div,add_div,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne'] at h
  exact h

lemma s_cut (T : Finset I) : D.s S ≤ D.R T + ∑ i ∈ S \ T, D.chi i :=
  (D.s_deletion S T).trans (add_le_add_left (D.s_exact T) _)

end DIFS

end DiagonalDimension
