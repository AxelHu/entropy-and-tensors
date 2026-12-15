import ExactTuza.Region
import ExactTuza.Binomial

/-! Pay for the nonclean rows in the weighted mean of block sizes. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def area (s : Sys ι V a b) := ∑ i ∈ s.I, (#(s.A i):ℝ)*s.weight i

def extraCost (b L : ℕ) := L*b^b*waste b L

def totalCost (b L : ℕ) := outsideCost b L + extraCost b L

lemma compensate (hb : 2 ≤ b) (hm : 0 < m) (hl : s.Long m) (hh : a+b ≤ L*m)
    {u : ℕ} (hu : u ≤ L*m) (he : ∀ i, s.Clean m i → u ≤ #(s.A i)) :
    (u:ℝ)*m*s.W ≤ (m:ℝ)*s.area + (extraCost b L:ℝ)*s.D := by
  let C := (L:ℝ)*(b:ℝ)^b
  have hw (i : ι) : 0 ≤ s.weight i := mass_nonneg _ _
  have hc : 0 ≤ C := by unfold C; positivity
  have hf (i) (hi : i ∈ s.I) :
      (u:ℝ)*m*s.weight i ≤ (m:ℝ)*((#(s.A i):ℝ)*s.weight i) +
        (if i ∈ s.dirty m then C else 0) := by
    by_cases hd : i ∈ s.dirty m
    · rw [if_pos hd]
      have hu' : (u:ℝ) ≤ (L:ℝ)*m := by exact_mod_cast hu
      have hm' := long_mass (s:= #(s.B i)) hb hm (le_trans (by omega : m ≤ 16*m) (hl i hi))
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu'
        (Nat.cast_nonneg _)) (hw i)).trans ?_
      apply le_trans _ (le_add_of_nonneg_left (by have := hw i; positivity))
      rw [mul_assoc (L:ℝ),← sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)
    rw [if_neg hd,add_zero,mul_comm (u:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by exact_mod_cast he i ⟨hi,hd⟩) (hw i)) (Nat.cast_nonneg _)
  have h := sum_le_sum hf
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_ite_mem,inter_eq_right.mpr (s.dirty_sub m),
    sum_const,nsmul_eq_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  have hh' : (#(s.dirty m):ℝ) ≤ (waste b L:ℝ)*s.D :=
    by exact_mod_cast s.dirty_count (by omega) hh
  refine (mul_le_mul_of_nonneg_right hh' hc).trans_eq ?_
  unfold C extraCost
  push_cast
  ring

theorem area_bound (hb : 2 ≤ b) (hm : b ≤ m) (hl : s.Long m) (hh : a+b ≤ L*m) :
    (#s.Y:ℝ)*m ≤ (m:ℝ)*s.area + (totalCost b L:ℝ)*s.D + (L:ℝ)*m^2*(1-s.W) := by
  obtain ⟨u,hu,he,h⟩ := region hb hm hl hh
  have hw := compensate hb (by omega) hl hh hu he
  have hy : (#s.Y:ℝ)*m ≤ (u:ℝ)*m+(outsideCost b L:ℝ)*s.D := by exact_mod_cast h
  have hu' : (u:ℝ) ≤ (L:ℝ)*m := by exact_mod_cast hu
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg m)) (sub_nonneg.mpr s.W_le)
  unfold totalCost
  push_cast
  linarith

end Sys

end ExactTuza
