import DiagonalDimension.LyapPieces

/-! Agreement with the usual piecewise, ambient-dimension-capped Lyapunov formula. -/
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

lemma exhausted {i : I} (hi : IsLeast (↑D.overshoot : Set I) i) :
    D.lyap = (earlier i).card + D.share i := by
  have he (j : I) : D.share j = (if j < i then 1 else 0) + (if j = i then D.share i else 0) := by
    rcases lt_trichotomy j i with h|rfl|h
    · simp only [if_pos h,if_neg h.ne,add_zero]
      exact D.fitted _ (preceding hi _ h)
    · simp
    · simp only [if_neg h.not_gt,if_neg h.ne',add_zero]
      exact D.not_fitted _ ((first_high hi).le.trans (D.step_mono h))
  change (∑ j, D.share j) = _
  rw [sum_congr rfl (fun j _ => he j),sum_add_distrib,sum_boole]
  simp [earlier]

def conventional : ℝ :=
  if he : D.overshoot.Nonempty then
    let i := D.overshoot.min' he
    (earlier i).card + (D.h - D.payment (earlier i))/D.chi i
  else (Fintype.card I:ℝ) * D.h / D.payment univ

lemma full_budget (he : ¬ D.overshoot.Nonempty) :
    D.lyap = Fintype.card I ∧ (Fintype.card I:ℝ) ≤ (Fintype.card I:ℝ)*D.h / D.payment univ := by
  have h (i : I) : D.payment (through i) ≤ D.h :=
    le_of_not_gt (fun hh => he ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  constructor
  · change (∑ j, D.share j) = _
    simp only [fun j => D.fitted j (h j),sum_const,card_univ,nsmul_eq_mul,mul_one]
  · rcases (univ : Finset I).eq_empty_or_nonempty with h₀|h₀
    · have h₁ : Fintype.card I = 0 := by rw [←card_univ,h₀,card_empty]
      simp [h₁]
    let i := univ.max' h₀
    have h₁ : through i = univ := by
      ext j
      simp [through, show j ≤ i from le_max' univ j (mem_univ _)]
    have hp : 0 < D.payment univ := sum_pos (fun j _ => D.chi_pos j) h₀
    rw [le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (h₁ ▸ h i) (Nat.cast_nonneg _)

lemma capped : D.lyap = min (Fintype.card I:ℝ) D.conventional := by
  unfold conventional
  split
  · rename_i he
    let i := D.overshoot.min' he
    have h : IsLeast (↑D.overshoot : Set I) i :=
      ⟨min'_mem _ _,fun _ hx => min'_le _ _ hx⟩
    have hh := partial_budget h
    have hc : ((earlier i).card:ℝ) + 1 ≤ Fintype.card I := by
      have h₀ : earlier i ⊂ univ :=
        ⟨subset_univ _,fun H => by simpa [earlier] using H (mem_univ i)⟩
      exact_mod_cast card_lt_card h₀
    rw [D.exhausted h]
    change _ = min _ (((earlier i).card:ℝ) + (D.h-D.payment (earlier i))/D.chi i)
    rw [←hh.1,min_eq_right (by linarith [hh.2.2] : (earlier i).card + D.share i ≤ Fintype.card I)]
  · rename_i he
    rw [(D.full_budget he).1,min_eq_left (D.full_budget he).2]

end DIFS

end DiagonalDimension
