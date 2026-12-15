import ReuleauxGaps.Obstruction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A mass estimate at the logarithmic endpoint. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter

def J (s t : ℝ) : ℝ := s/(max s t)^2

lemma J_nonneg {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 ≤ J s t :=
  div_nonneg hs.le (sq_nonneg _)

lemma J_cont {s : ℝ} (hs : 0 < s) : Continuous (J s) :=
  continuous_const.div (by fun_prop) (fun t => pow_ne_zero _ (hs.trans_le (le_max_left s t)).ne')

lemma J_int {s : ℝ} (hs : 0 < s) : Integrable (J s) area := by
  unfold area half
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact (J_cont hs).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma J_row {s : ℝ} (hs : s ∈ half) : ∫ t, J s t ∂area ≤ 2 := by
  have hp := hs.1
  have hb := hs.2.le
  have hv : 0 < L/2 := hp.trans_le hb
  unfold area half
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hv.le,
    ← intervalIntegral.integral_add_adjacent_intervals
       ((J_cont hp).intervalIntegrable 0 s) ((J_cont hp).intervalIntegrable s (L/2))]
  have h1 : (∫ t in (0:ℝ)..s, J s t) = 1 := calc
    _ = ∫ _ in (0:ℝ)..s, s/s^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hp.le]
      intro t ht
      exact congrArg (fun b => s/b^2) (max_eq_left ht.2)
    _ = 1 := by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero];field_simp
  have h2 : (∫ t in s..L/2, J s t) = (-s)/(L/2)-(-s)/s := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => (-s)/t)
      _ ((J_cont hp).intervalIntegrable _ _)
    rw [uIcc_of_le hb]
    intro t ht
    have ht' := hp.trans_le ht.1
    convert (hasDerivAt_const t (-s)).div (hasDerivAt_id' t) ht'.ne' using 1
    simp [J,max_eq_right ht.1]
  rw [h1,h2, neg_div,neg_div, div_self hp.ne']
  linarith [div_pos hp hv]

instance : IsFiniteMeasure area := by
  unfold area half
  infer_instance

lemma ae_pair : ∀ᵐ z ∂area.prod area, z.1 ∈ half ∧ z.2 ∈ half :=
  (Measure.quasiMeasurePreserving_fst.ae ae_half).and
    (Measure.quasiMeasurePreserving_snd.ae ae_half)
