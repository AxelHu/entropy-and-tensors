import PadicOverlap.Denominator

/-! Entropy bounded by the length of a finite description. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {Ω Y Z : Type*} [Fintype Ω] (μ : Law Ω)

lemma H_mono (F : Ω → Y) (k : Ω → Z) (reads : ∀ x y, k x = k y → F x = F y) :
    μ.H F ≤ μ.H k := by
  rw [← sub_nonneg, μ.H_diff]
  refine sum_nonneg fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with he|hp
  · simp [← he]
  have hsub : cell k x ⊆ cell F x := fun y hy =>
    mem_cell.mpr (reads y x (mem_cell.mp hy))
  have hm : μ.mass (cell k x) ≤ μ.mass (cell F x) :=
    sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => μ.nn y
  exact mul_nonneg hp.le (Real.log_nonneg
    ((one_le_div (hp.trans_le (μ.self_le k x))).mpr hm))

lemma occupied [Fintype Z] (k : Ω → Z) :
    ∑ x, μ.p x / μ.mass (cell k x) ≤ (Fintype.card Z : ℝ) := by
  cases isEmpty_or_nonempty Ω with
  | inl h => simp
  | inr h =>
    obtain ⟨y⟩ := h
    have hr := μ.normalize_cell (fun _ => ()) k y
    have hf (x : Ω) : cell (finer (fun _ : Ω => ()) k) x = cell k x := by
      ext
      simp [finer]
    simp_rw [hf, show cell (fun _ : Ω => ()) y = univ from by ext; simp] at hr
    exact hr

theorem H_bound [Fintype Z] [Nonempty Z] (k : Ω → Z) :
    μ.H k ≤ Real.log (Fintype.card Z) := by
  let a := (Fintype.card Z : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hs (x : Ω) : μ.p x * -Real.log (μ.mass (cell k x)) ≤
      μ.p x * Real.log a + μ.p x / μ.mass (cell k x) / a - μ.p x := by
    rcases (μ.nn x).eq_or_lt with he|hp
    · simp [← he]
    have h := hp.trans_le (μ.self_le k x)
    have hi := Real.log_le_sub_one_of_pos (div_pos (div_pos one_pos h) ha)
    rw [Real.log_div (div_pos one_pos h).ne' ha.ne', Real.log_div one_ne_zero h.ne',
      Real.log_one] at hi
    have hb := mul_le_mul_of_nonneg_left hi hp.le
    simp only [mul_sub, ← mul_div_assoc, mul_one, mul_zero] at hb
    linarith
  have hh := sum_le_sum (s := univ) fun x _ => hs x
  rw [sum_sub_distrib, sum_add_distrib, show (∑ x, μ.p x / μ.mass (cell k x) / a) =
      (∑ x, μ.p x / μ.mass (cell k x)) / a by simp only [div_eq_mul_inv, ← sum_mul], ← sum_mul, μ.total,
    one_mul] at hh
  have hoc := (div_le_one ha).mpr (μ.occupied k)
  unfold H
  simp only [mul_neg, sum_neg_distrib] at hh
  change _ ≤ Real.log a
  linarith

theorem H_code [Fintype Z] [Nonempty Z] (F : Ω → Y) (k : Ω → Z)
    (reads : ∀ x y, k x = k y → F x = F y) : μ.H F ≤ Real.log (Fintype.card Z) :=
  (μ.H_mono _ _ reads).trans (μ.H_bound k)

end Law

end PadicOverlap
