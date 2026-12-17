import ParabolicLayers.CurveGrid
import ParabolicLayers.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Every real algebraic curve has zero mass for the concrete eight-map witness.
We use the paper's finite-fibre argument before passage to the infinite product:
condition on the common tail and j-digits, and count choices of i and k. -/

noncomputable section
namespace ParabolicLayers
open Finset Polynomial MeasureTheory Metric Filter Topology
open scoped Classical

lemma grid_hits (n : ℕ) (j : Bits n) (p : Plane) (P : PlanePoly) (hP : P ≠ 0) :
    (∑ i : Bits n, (univ.filter (fun k : Bits n =>
      curveEval P (act (zip i j k) p) = 0)).card) ≤
      2^n * (P.natDegree + P.leadingCoeff.natDegree) := by
  let x := fun i : Bits n => p.1/2^n + X i j
  let y := fun i k : Bits n => (straight p).2/4^n + Z k + (x i)^2
  have hx : Function.Injective x := by
    intro i l he
    by_contra hh
    have g := X_fixed_gap hh j
    have e : X i j = X l j := add_left_cancel he
    rw [e,sub_self,abs_zero] at g
    exact (not_le_of_gt (by positivity)) g
  have hy (i) : Function.Injective (y i) := by
    intro k l he
    by_contra hh
    have g := Z_gap hh
    have e : Z k = Z l := add_left_cancel (add_right_cancel he)
    rw [e,sub_self,abs_zero] at g
    exact (not_le_of_gt (by positivity)) g
  simpa only [act_zip,bend,card_bits,Nat.mul_add,Nat.mul_comm P.leadingCoeff.natDegree] using
    curveGrid_count x y hx hy P hP

lemma curve_mass_words (n : ℕ) (P : PlanePoly) (hP : P ≠ 0) :
    (8:ℝ)^n * μ.real {p | curveEval P p = 0} ≤
      2^n * (2^n * (P.natDegree + P.leadingCoeff.natDegree)) := by
  classical
  let S : Set Plane := {p | curveEval P p = 0}
  have hs : MeasurableSet S := (isClosed_eq (curveEval_cont P) continuous_const).measurableSet
  have col (j : Bits n) :
      ∑ i : Bits n, ∑ k : Bits n, μ.real (act (zip i j k) ⁻¹' S) ≤
        2^n * (P.natDegree + P.leadingCoeff.natDegree) := by
    let f (i k : Bits n) := (act (zip i j k) ⁻¹' S).indicator (1 : Plane → ℝ)
    have hi (i k) : Integrable (f i k) μ :=
      (integrable_const _).indicator ((act_cont _).measurable hs)
    have hm (i k : Bits n) : μ.real (act (zip i j k) ⁻¹' S) = ∫ p, f i k p ∂μ :=
      (integral_indicator_one ((act_cont _).measurable hs)).symm
    simp_rw [hm,←integral_finset_sum _ (fun k _ => hi _ k)]
    rw [←integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun k _ => hi i k))]
    calc
      _ ≤ ∫ _ : Plane, (2:ℝ)^n * (P.natDegree + P.leadingCoeff.natDegree) ∂μ := by
        apply integral_mono (integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun k _ => hi i k))) (integrable_const _)
        intro p
        have hg := grid_hits n j p P hP
        simp only [Finset.card_filter] at hg
        change (∑ i : Bits n, ∑ k : Bits n, (if curveEval P (act (zip i j k) p) = 0 then (1:ℝ) else 0)) ≤ (2:ℝ)^n * (P.natDegree + P.leadingCoeff.natDegree)
        exact_mod_cast (show (∑ i : Bits n, ∑ k : Bits n,
          if curveEval P (act (zip i j k) p) = 0 then (1 : ℕ) else 0) ≤ _ from hg)
      _ = _ := by simp
  obtain ⟨e,he⟩ := zip_equiv n
  change (8:ℝ)^n * μ.real S ≤ _
  rw [←word_sum n S hs,←Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,he]
  rw [sum_comm]
  simpa only [sum_const,card_univ,card_bits,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
    sum_le_sum (s:=univ) (fun j _ => col j)

theorem algebraic_curve_null (P : PlanePoly) (hP : P ≠ 0) :
    μ {p | curveEval P p = 0} = 0 := by
  let S : Set Plane := {p | curveEval P p = 0}
  have hb (n : ℕ) : μ.real S ≤ (P.natDegree + P.leadingCoeff.natDegree : ℝ)/(2:ℝ)^n := by
    have h := curve_mass_words n P hP
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^n * 2^n)).mp
    have e : (2:ℝ)^n * 2^n * 2^n = 8^n := by rw [←mul_pow,←mul_pow]; norm_num
    calc
      _ = (8:ℝ)^n * μ.real S := by rw [←e]; ring
      _ ≤ _ := h
      _ = _ := by ring
  have ht : Tendsto (fun n : ℕ => (P.natDegree + P.leadingCoeff.natDegree : ℝ)/2^n)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds (x := (P.natDegree + P.leadingCoeff.natDegree : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hz ENNReal.toReal_nonneg)
    |>.resolve_right (measure_ne_top _ _)

end ParabolicLayers
