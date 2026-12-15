import SecondTransition.Margin
import SecondTransition.Young
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

def contact (h : ℕ) := (((h:ℝ)-1)/h) ^ (1/(h:ℝ))

def critical (h : ℕ) := ((h:ℝ)+1)/rate h (contact h)

lemma contact_spec (hh : 2 ≤ h) :
    0 < contact h ∧ contact h < 1 ∧ (h:ℝ)*contact h^h=h-1 := by
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have ht : (0:ℝ) < h := by linarith
  have h0 := div_pos (show (0:ℝ) < h-1 by linarith) ht
  have h1 : ((h:ℝ)-1)/h < 1 := (div_lt_one ht).mpr (by linarith)
  unfold contact
  refine ⟨Real.rpow_pos_of_pos h0 _,Real.rpow_lt_one h0.le h1 (by positivity),?_⟩
  rw [←Real.rpow_mul_natCast h0.le,div_mul_cancel₀ _ ht.ne',Real.rpow_one,mul_div_cancel₀ _ ht.ne']

lemma contact_rate (hh : 2 ≤ h) :
    0 < rate h (contact h) ∧ rate h (contact h) ≤ 1 :=
  rate_range hh (contact_spec hh).1 (contact_spec hh).2.1 (contact_spec hh).2.2

lemma critical_gt (hh : 2 ≤ h) : (h:ℝ) < critical h := by
  obtain ⟨h1,h2⟩ := contact_rate hh
  apply (lt_div_iff₀ h1).mpr
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) h)]

theorem critical_covered (hh : 2 ≤ h) (hβ : 0 ≤ β) :
    covered h β ↔ β ≤ critical h := by
  obtain ⟨h0,h1,h2⟩ := contact_spec hh
  rw [critical,le_div_iff₀ (contact_rate hh).1]
  constructor
  · intro hc
    have ha := hc _ h0.le h1.le
    change β*output h (contact h)-(h+1)*contact h^h ≤ 0 at ha
    rw [output_self h h0,←mul_assoc] at ha
    exact le_of_mul_le_mul_right (sub_nonpos.mp ha) (pow_pos h0 h)
  intro ha w hw _
  change β*output h w-(h+1)*w^h ≤ 0
  apply sub_nonpos.mpr
  apply (mul_le_mul_of_nonneg_left (output_bound hh h0 h2 hw) hβ).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (pow_nonneg hw h)

theorem profit_positive (hh : 2 ≤ h) (hβ : 0 ≤ β) :
    (∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ 0 < profit h β w) ↔ critical h < β := by
  rw [←not_le,←critical_covered hh hβ,covered]
  push Not
  rfl

lemma critical_three : critical 2 = 9 + 6*Real.sqrt 2 := by
  obtain ⟨h0,_,h2⟩ := contact_spec (show 2 ≤ (2:ℕ) by omega)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hu := Real.sqrt_nonneg 2
  push_cast at h2
  have h4 : contact 2 = Real.sqrt 2/2 := by
    have h5 : (contact 2-Real.sqrt 2/2)*(contact 2+Real.sqrt 2/2) = 0 := by
      linarith only [h2,h3]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right (by linarith))
  unfold critical
  apply (div_eq_iff (contact_rate (show 2 ≤ (2:ℕ) by omega)).1.ne').mpr
  unfold rate
  rw [show contact 2 ^ 2 = 1/2 by linarith only [h2],h4]
  push_cast
  linarith only [h3]

/-- The two-scale pricing inequality with the exact breakpoint. -/
theorem critical_margin (hh : 2 ≤ h) (hβ : 0 ≤ β) (hb : β < critical h) :
    ∃ L : ℝ, 0 < L ∧ ∀ {I : Finset ℕ} (P : Profile I), P.time ≤ β →
      ∀ δ : ℝ, 0 ≤ δ →
      (∑ i ∈ I, P.actual h δ i) + L * (∑ i ∈ I, P.exposure h i) ≤
        4*δ*∑ i ∈ I, P.x i := by
  exact uniform_margin hh hβ hb ((critical_covered hh (hβ.trans hb.le)).mpr le_rfl)


end SecondTransition
end
