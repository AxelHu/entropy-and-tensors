import ExactTuza.Envelope

/-! Near the optimal envelope no short row can occur, and the number of defective coordinates is strictly below m. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

variable {v M : ℝ}

def Thin (s : Sys ι V a b) (m L : ℕ) :=
  (2:ℝ)*lossFactor b L*m^b*(1-s.W) ≤ 1

lemma thin_kept (s : Sys ι V a b) (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v)
    (hc : Ceiling a b v M)
    (hn : (8:ℝ)*lossFactor b L*(M-s.capacity v) ≤ m) : (s.kept m).Thin m L := by
  have he := s.envelope h hv hc
  have hm : (0:ℝ) < m := by exact_mod_cast h.mp
  have hp := mul_le_mul_of_nonneg_right (hc.base h hv)
    (sub_nonneg.mpr (s.kept m).W_le)
  have hx : (m:ℝ)^(b+1)*(1-(s.kept m).W) ≤ 4*(M-s.capacity v) := by linarith
  have hu := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2*lossFactor b L)
  unfold Thin
  apply le_of_mul_le_mul_right _ hm
  rw [pow_succ] at hu
  linarith

lemma thin_nonempty (h : Ready a b m L) (ht : s.Thin m L) : s.I.Nonempty := by
  by_contra! he
  have hz : s.W = 0 := by simp [W,he]
  unfold Thin at ht
  rw [hz,sub_zero,mul_one] at ht
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.mp
  have hh : (1:ℝ) ≤ lossFactor b L := by exact_mod_cast h.loss_pos
  nlinarith [one_le_pow₀ hm (n:=b)]

lemma thin_long (h : Ready a b m L) (ht : (s.kept m).Thin m L) : s.Long m := by
  intro i hi
  by_contra he
  have hu : i ∈ s.shorts m := mem_filter.mpr ⟨hi,he⟩
  have hw : s.weight i ≤ 1-(s.kept m).W :=
    (single_le_sum (f:=s.weight) (fun _ _ => mass_nonneg _ _) hu).trans (s.short_weight m)
  have hh : (↑((#(s.B i)+b).choose b):ℝ) ≤ (lossFactor b L:ℝ)*m^b := by
    have hh := short_count h hu
    rw [mul_pow] at hh
    exact_mod_cast hh.trans (Nat.mul_le_mul_right _ h.loss_large)
  have ha := mul_le_mul hh hw (mass_nonneg _ _) (by positivity)
  rw [weight,cost_unit] at ha
  unfold Thin at ht
  linarith

lemma kept_self (hl : s.Long m) : s.kept m = s := by
  unfold kept
  simp only [filter_true_of_mem hl]

lemma thin_defects (h : Ready a b m L) (ht : s.Thin m L) : s.D < m := by
  have hd := s.defects (by have := h.hb; omega) h.top
  have hm : (0:ℝ) < m := by exact_mod_cast h.mp
  unfold Thin at ht
  have hh := mul_le_mul_of_nonneg_right ht hm.le
  rw [pow_succ] at hd
  have he : (s.D:ℝ) < m := by linarith
  exact_mod_cast he

end Sys

end ExactTuza
