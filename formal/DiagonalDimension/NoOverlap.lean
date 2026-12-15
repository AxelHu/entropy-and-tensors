import DiagonalDimension.RestrictedLabel

/-! Distinct single-coordinate affine maps give the capped Lyapunov formula for the natural rates. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

def scalar (x : W A n) (i : I) (p : ℝ) := D.B x i + D.L x i * p

def NoOverlap := ∀ (n : ℕ) (i : I), Function.Injective (fun x : W A n => D.scalar x i)

omit [Fintype I] in
lemma free_R (h : D.NoOverlap) (hne : S.Nonempty) : D.R S = D.h := by
  obtain ⟨i,hi⟩ := hne
  have he (n : ℕ) : D.E S n = n * D.h := by
    refine Eq.trans ?_ (words_H D.μ D.pos n)
    exact (D.law n).H_congr fun x y => by
      rw [id_eq,id_eq]
      refine ⟨fun e => h n i ?_, fun e => congrArg _ e⟩
      obtain ⟨hl,hb⟩ := (D.label_iff S x y).mp e
      funext p
      simp [scalar,hl,hb i hi]
  refine tendsto_nhds_unique (D.E_limit S) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
  rw [he,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

theorem free_s (sep : D.Separate) (h : D.NoOverlap) :
    D.s S = min D.h (∑ i ∈ S, D.chi i) := by
  have hu : D.s S ≤ D.h := by
    rcases S.eq_empty_or_nonempty with e|e
    · rw [e,s_empty]
      exact H_ge D.μ id
    · exact (D.s_exact S).trans_eq (D.free_R S h e)
  refine le_antisymm (le_min hu (by simpa [D.R_empty] using D.s_cut S ∅)) ?_
  obtain ⟨T,_,he⟩ := D.exact_cut S sep
  rw [he]
  rcases T.eq_empty_or_nonempty with e|e
  · simp [e,D.R_empty]
  · rw [D.free_R T h e]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right
      (sum_nonneg fun i _ => (D.chi_pos i).le))

end DIFS

end DiagonalDimension
