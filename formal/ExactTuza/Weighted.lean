import ExactTuza.Stability

/-! Simultaneous weighted optimum and complete equality description. The actual large sides need only have size at most a. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

variable {v M : ℝ}

lemma cap_at_most (s : Sys ι V a b) (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) (hc : Ceiling a b v M) :
    s.capacity v ≤ M :=
  (s.envelope h hv hc).trans (sub_le_self _
    (mul_nonneg (div_nonneg (hc.pos h hv).le (by norm_num))
      (sub_nonneg.mpr (s.kept m).W_le)))

theorem weighted (s : Sys ι V a b) (hb : 2 ≤ b) (ha : threshold b ≤ a)
    (hv : 0 ≤ v) (hc : Ceiling a b v M) :
    s.objective v ≤ M ∧
      (s.objective v = M ↔ ∃ n, s.Standard n ∧ price a b v n = M) := by
  have h := ready hb ha
  have hv : -(a:ℝ) ≤ 4*v := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have he := s.trace.cap_at_most h hv hc
  have hn := s.capacity_le v
  refine ⟨hn.trans he,?_⟩
  constructor
  · intro ht
    obtain ⟨n,hg,hp⟩ := s.near h hv hc (by rw [ht,sub_self,mul_zero]; positivity)
    have hh := le_antisymm hn (he.trans_eq ht.symm)
    exact ⟨n,⟨hg,(s.capacity_eq v).mp hh⟩,hp.symm.trans (hh.symm.trans ht)⟩
  rintro ⟨n,hg,rfl⟩
  exact ((s.capacity_eq v).mpr hg.2).trans (hg.1.cap v)

lemma private_size {n : ℕ} (he : s.Standard n) (hi : i ∈ s.I) :
    #(s.outer i) = a-n := by
  have hx := s.outer_sum i
  rw [he.1.size hi,he.2.1 i hi] at hx
  omega

lemma near_linear (s : Sys ι V a b) (hb : 2 ≤ b) (ha : threshold b ≤ a)
    (hv : -(a:ℝ) ≤ 4*v) (hc : Ceiling a b v M)
    (hn : (4096:ℝ)*b*lossFactor b (1024*b)*(M-s.objective v) ≤ a) :
    ∃ n, s.Core n ∧ s.trace.capacity v = price a b v n := by
  let m := a/(256*b)
  have h := ready hb ha
  have hh : a ≤ 512*b*m := by
    have ht : a < (m+1)*(256*b) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self m)
    have hp : 0 < m := h.mp
    nlinarith
  apply s.near h hv hc
  have he : (a:ℝ) ≤ 512*b*m := by exact_mod_cast hh
  have hp : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<512*b by positivity)
  exact (le_trans (by convert hn using 1; ring) he)

#print axioms weighted

end Sys

end ExactTuza
