import ExactTuza.Pieces

/-! A single real-weight estimate controls the whole support and records a quantitative margin for stability. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

variable {v M : ℝ}

def share (s : Sys ι V a b) (v : ℝ) (i : ι) := (a:ℝ)- #(s.B i)+v

def capacity (s : Sys ι V a b) (v : ℝ) := (#s.Y:ℝ)+ ∑ i ∈ s.I, s.share v i

lemma long_area (h : Ready a b m L) (hc : Ceiling a b v M) (hl : s.Long m) :
    s.area + (∑ i ∈ s.I, s.share v i) ≤ M*s.W := by
  unfold area W
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hn : 1 ≤ #(s.B i) := le_trans (by have := h.mp; omega) (hl i hi)
  have he := mul_le_mul_of_nonneg_right (hc _ hn (s.lim i hi)) (mass_nonneg #(s.B i) b)
  rw [price,add_mul,mul_assoc,cost_unit,mul_one] at he
  rw [card_A hi,Nat.cast_add]
  exact he

lemma allowance (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) (hc : Ceiling a b v M) :
    (slackCost b L:ℝ)*m^b ≤ M/4 := by
  have ht : (4:ℝ)*slackCost b L ≤ m := by exact_mod_cast h.big.le
  have he := hc.base h hv
  rw [pow_succ] at he
  linarith [mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) b)]

lemma long_capacity (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) (hc : Ceiling a b v M)
    (hl : s.Long m) : s.capacity v ≤ M*s.W+M/4*(1-s.W) := by
  have h₁ := short_union h.hb h.bm hl h.top
  have h₂ := mul_le_mul_of_nonneg_right (allowance h hv hc) (sub_nonneg.mpr s.W_le)
  have h₃ := long_area h hc hl
  unfold capacity
  linarith

lemma short_sum (s : Sys ι V a b) (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) (hc : Ceiling a b v M) :
    (∑ i ∈ s.shorts m, s.share v i) + #(s.shorts m)*(b:ℝ) ≤ M/2*(1-(s.kept m).W) := by
  have hu := sum_le_sum (fun i hi => short_unit (s:=s) (i:=i) h hv hc hi)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (s.short_weight m)
    (half_pos (hc.pos h hv)).le)

theorem envelope (s : Sys ι V a b) (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v)
    (hc : Ceiling a b v M) :
    s.capacity v ≤ M-M/4*(1-(s.kept m).W) := by
  have h₁ : (#s.Y:ℝ) ≤ #(s.kept m).Y + #(s.shorts m)*(b:ℝ) := by
    exact_mod_cast s.part_cover m
  have h₂ := long_capacity h hv hc (s.kept_long m)
  have h₃ := s.short_sum h hv hc
  have h₄ := s.parts m (s.share v)
  have h₅ : (s.kept m).share v = s.share v := rfl
  unfold capacity at *
  rw [h₅] at h₂
  linarith

#print axioms envelope

end Sys

end ExactTuza
