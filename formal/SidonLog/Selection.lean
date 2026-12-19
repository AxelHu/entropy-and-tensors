import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shift selection in Section 5. The two kinds of constraints
(active and newly exposed) may be mixed in any finite family. -/
namespace SidonLog
open Finset

noncomputable def fails (T v : ℝ) : ℝ := if T < v then 1 else 0

theorem markov {α : Type*} (S : Finset α) (v : α → ℝ) (b T : ℝ)
    (hb : 0 ≤ b) (ht : 0 ≤ T) (hv : ∀ s ∈ S, 0 ≤ v s)
    (hm : ∑ s ∈ S, v s ≤ b*S.card*T) :
    ∑ s ∈ S, fails T (v s) ≤ b*S.card := by
  rcases ht.eq_or_lt with h | h
  · subst T
    have he (s : α) (hs : s ∈ S) : fails 0 (v s) = 0 := by
      have hu := (single_le_sum hv hs).trans hm
      rw [mul_zero] at hu
      exact if_neg hu.not_gt
    rw [sum_congr rfl he,sum_const_zero]
    positivity
  · apply le_of_mul_le_mul_right _ h
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) hm
    intro s hs
    unfold fails
    split <;> linarith [hv s hs]

theorem select_shift {α ι : Type*} (S : Finset α) (I : Finset ι)
    (v : ι → α → ℝ) (b T : ι → ℝ) (hne : S.Nonempty)
    (hb : ∀ i ∈ I, 0 ≤ b i) (small : ∑ i ∈ I, b i < 1)
    (ht : ∀ i ∈ I, 0 ≤ T i) (hv : ∀ i ∈ I, ∀ s ∈ S, 0 ≤ v i s)
    (hm : ∀ i ∈ I, ∑ s ∈ S, v i s ≤ b i * S.card * T i) :
    ∃ s ∈ S, ∀ i ∈ I, v i s ≤ T i := by
  by_contra! none
  have lo (s : α) (hs : s ∈ S) : (1:ℝ) ≤ ∑ i ∈ I, fails (T i) (v i s) := by
    obtain ⟨i,hi,hv'⟩ := none s hs
    have pos (j : ι) (_ : j ∈ I) : 0 ≤ fails (T j) (v j s) := by
      unfold fails; split <;> simp
    exact le_trans (by simp [fails,hv']) (single_le_sum pos hi)
  have a := sum_le_sum lo
  rw [sum_const,nsmul_eq_mul,mul_one,sum_comm] at a
  have e := a.trans (sum_le_sum (fun i hi =>
    markov S (v i) (b i) (T i) (hb i hi) (ht i hi) (hv i hi) (hm i hi)))
  rw [←sum_mul] at e
  have hpos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hne
  exact e.not_gt (by simpa using mul_lt_mul_of_pos_right small hpos)

theorem two_thresholds (b N : ℝ) :
    b^3*N = b*N*b^2 ∧ b^2*N = b*N*b := by constructor <;> ring

end SidonLog
