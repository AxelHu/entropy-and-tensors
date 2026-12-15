import DiagonalDimension.NoOverlap

/-! Read coordinates in Lyapunov order, with no requirement of distinct exponents. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] [LinearOrder I]

def through (i : I) := univ.filter (· ≤ i)
def earlier (i : I) := univ.filter (· < i)

def liftAt (i : I) := D.s (through i) - D.s (earlier i)
def dim := ∑ i, D.liftAt i / D.chi i

omit [LinearOrder I] in
lemma s_mono : Monotone D.s := by
  intro S T he
  simpa [sdiff_eq_empty_iff_subset.mpr he] using D.s_deletion S T

lemma liftAt_nn (i : I) : 0 ≤ D.liftAt i :=
  sub_nonneg.mpr (D.s_mono (by intro j hj; simp [through,earlier] at *; exact le_of_lt hj))


omit [LinearOrder I] in
lemma s_step (S T : Finset I) (i : I) (h : ∀ j, j ∈ S ∧ j ∉ T ↔ j = i) :
    D.s S - D.s T ≤ D.chi i := by
  have he : S \ T = {i} := by ext j; rw [mem_sdiff,mem_singleton,h]
  have hh := D.s_deletion S T
  rw [he,sum_singleton] at hh
  linarith

lemma liftAt_cap (i : I) : D.liftAt i ≤ D.chi i := by
  apply D.s_step
  intro j
  simp [through,earlier,le_antisymm_iff,not_lt]

lemma dim_nn : 0 ≤ D.dim :=
  sum_nonneg fun i _ => div_nonneg (D.liftAt_nn i) (D.chi_pos i).le

lemma telescope (S : Finset I) (hl : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S) :
    ∑ i ∈ S, D.liftAt i = D.s S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · simp [he,D.s_empty]
    let i := S.max' he
    have hi : i ∈ S := max'_mem S he
    have hj (j : I) : j ∈ S ↔ j ≤ i :=
      ⟨fun h => le_max' S j h,hl i hi j⟩
    have h₀ : through i = S := by ext; simp [through,hj]
    have h₁ : earlier i = S.erase i := by
      ext j
      simp [earlier,hj,lt_iff_le_and_ne,and_comm]
    have h₂ : ∀ a ∈ S.erase i, ∀ j, j ≤ a → j ∈ S.erase i := by
      simp only [←h₁,earlier,mem_filter,mem_univ,true_and]
      exact fun _ ha _ h => lt_of_le_of_lt h ha
    rw [←sum_erase_add _ _ hi,ih _ (erase_ssubset hi) h₂,liftAt,h₀,h₁]
    ring

end DIFS

end DiagonalDimension
