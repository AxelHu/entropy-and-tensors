import DiagonalDimension.CutTimes

/-! Total projected cost after paying once for each unrecorded coordinate tail. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

def cores (S : Mask I m) : Mask I m := fun j => D.core (S j)

omit [Fintype I] in
lemma cores_anti {S : Mask I m} (hs : Antitone S) : Antitone (D.cores S) :=
  fun _ _ h => D.core_nested (hs h)

lemma account (sep : D.Separate) (S : Mask I m) :
    (∑ j, D.R (D.cores S j)) - (∑ i, duration (D.cores S) i * D.chi i) =
    (∑ j, D.s (S j)) - (∑ i, duration S i * D.chi i) := by
  rw [←mask_sum,←mask_sum,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [core_rate _ _ sep,cores]
  have h := sum_sdiff (D.core_sub (S j)) (f:=D.chi)
  linarith

def spill := ∑ i, (2+D.chi i)

lemma full_bound (L M n : ℕ) (hM : D.LongEnough L M) :
    (∑ i, ((n:ℝ)*(L+2) - duration (D.stage L M n) i * D.chi i)) ≤
    n * D.spill := by
  rw [spill,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [stage_duration _ _ hM]
  linarith only [mul_le_mul_of_nonneg_left (D.exit_lower L i) (Nat.cast_nonneg (α:=ℝ) n)]

variable [LinearOrder I]

lemma price_bound (sep : D.Separate) (hm : Monotone D.chi)
    (L M n : ℕ) (hM : D.LongEnough L M) :
    (∑ j, D.R (D.cores (D.stage L M n) j)) +
      (∑ i, ((n:ℝ)*(L+2) - duration (D.cores (D.stage L M n)) i * D.chi i)) ≤
    n * (D.income L + D.spill) := by
  have h := D.account sep (D.stage L M n)
  rw [D.stage_flow L hm hM] at h
  have hh := D.full_bound L M n hM
  rw [sum_sub_distrib] at hh ⊢
  linarith only [h,hh]

lemma choose_depth {a b : ℝ} (ha : a < D.dim) (hb : D.dim < b) :
    ∃ L : ℕ, 0 < L ∧ a*(L+1) < D.income L - 3 ∧ D.income L + D.spill + 2 < b*(L+1) := by
  obtain ⟨L,hL,h₁,h₂⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    ((small_fixed (a + 3 + ∑ i, D.liftAt i) (sub_pos.mpr ha)).and
      (small_fixed (D.spill+2-b) (sub_pos.mpr hb)))).exists
  exact ⟨L,hL,by linarith only [h₁,D.income_lower L],by linarith only [h₂,D.income_upper L]⟩

end DIFS

end DiagonalDimension
