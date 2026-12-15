import ExactTuza.Effective

/-! Weighted optimization and rigidity with penalties as well as rewards for rows. No relation between the original cap a and its effective scale u is required beyond their price inequalities. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

variable {u : ℕ} {v M : ℝ}

lemma penalty (s : Sys ι V a b) (h : Effective a b v u) (hc : Ceiling a b v M) :
    s.capacity v + #(s.removed u) * ((u:ℝ)/8) ≤ M :=
  (s.trim_payment h.rdy h.higher).trans
    ((s.trim u).cap_at_most h.rdy h.shift (h.at_cap hc))

lemma cap_signed (s : Sys ι V a b) (h : Effective a b v u) (hc : Ceiling a b v M) :
    s.capacity v ≤ M :=
  (le_add_of_nonneg_right (by positivity)).trans (s.penalty h hc)

lemma all_small (s : Sys ι V a b) (h : Effective a b v u) (hc : Ceiling a b v M)
    (hn : (8:ℝ)*lossFactor b (1024*b)*(M-s.capacity v) ≤ ↑(u/(256*b))) :
    (s.trim u).I = s.I := by
  apply trim_full
  by_contra! he
  have hp : (1:ℝ) ≤ #(s.removed u) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
  have hh := s.penalty h hc
  have hl : (u:ℝ) ≤ 8*(M-s.capacity v) := by
    linarith [mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ u/8)]
  have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (lossFactor b (1024*b)))
  have hb := h.hb
  have hu : (2:ℝ)* ↑(u/(256*b)) ≤ u := by
    exact_mod_cast (Nat.mul_le_mul_right (u/(256*b)) (by omega : 2 ≤ 256*b)).trans h.rdy.lo
  have hm : (0:ℝ) < ↑(u/(256*b)) := by exact_mod_cast h.rdy.mp
  have hf : (1:ℝ) ≤ lossFactor b (1024*b) := by exact_mod_cast h.rdy.loss_pos
  linarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α:=ℝ) u)]

theorem near_signed (s : Sys ι V a b) (h : Effective a b v u) (hc : Ceiling a b v M)
    (hn : (4096:ℝ)*b*lossFactor b (1024*b)*(M-s.objective v) ≤ u) :
    ∃ n, s.Core n ∧ s.trace.capacity v = price a b v n := by
  have hb := h.hb
  have hp : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
  have hd : (8:ℝ)*lossFactor b (1024*b)*(M-s.trace.capacity v) ≤ ↑(u/(256*b)) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<512*b by positivity)
    refine le_trans ?_ (hn.trans h.fee)
    have he := mul_le_mul_of_nonneg_left (s.capacity_le v)
      (by positivity : (0:ℝ) ≤ 4096*b*lossFactor b (1024*b))
    linarith
  have hh := s.trace.all_small h hc hd
  let t := s.trace.trim u
  have hs : t.I = s.trace.I := hh
  have hu := (le_add_of_nonneg_right (by positivity)).trans (s.trace.trim_payment h.rdy h.higher)
  have he := t.thin_kept h.rdy h.shift (h.at_cap hc) ((mul_le_mul_of_nonneg_left
    (sub_le_sub_left hu M) (by positivity)).trans hd)
  have hl := thin_long h.rdy he
  rw [kept_self hl] at he
  have hi := thin_nonempty h.rdy he
  have ht := rigid hb hl h.rdy.hm (thin_defects h.rdy he) hi
    (fun i _ => by rw [Y,hs]; exact inter_subset_right)
  unfold Long at hl
  unfold Complete sides Y at ht
  rw [hs] at hl ht hi
  obtain ⟨n,hg⟩ := core_of_complete (s:=s) hl h.rdy.mp hi ht
  exact ⟨n,hg,hg.cap v⟩

#print axioms near_signed

end Sys

end ExactTuza
