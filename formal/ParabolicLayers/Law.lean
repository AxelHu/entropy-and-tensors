import ParabolicLayers.System

/-! An explicit invariant probability, via the coding of the conjugate diagonal system. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

open DiagonalDimension

def D : DIFS Digit Bool where
  μ := {
    p := fun _ => 1/8
    nn := fun _ => by norm_num
    total := by norm_num [Fintype.card_prod] }
  pos := fun _ => by norm_num
  r := fun _ i => if i then 1/4 else 1/2
  b := fun d i => if i then v d else u d
  rpos := by intro d i; cases i <;> norm_num
  rlt := by intro d i; cases i <;> norm_num

def chart (w : Bool → ℝ) : Plane := bend (w false,w true)

lemma chart_cont : Continuous chart :=
  (continuous_apply false).prodMk
    ((continuous_apply true).add ((continuous_apply false).pow 2))

lemma chart_act (d : Digit) : chart ∘ D.act d = branch d ∘ chart := by
  funext w
  rw [Function.comp_apply,Function.comp_apply,chart,chart,branch_bend]
  congr 1
  ext <;> dsimp [DIFS.act,D] <;> ring

def μ := D.selfAffine.map chart

instance prob : IsProbabilityMeasure μ :=
  Measure.isProbabilityMeasure_map chart_cont.measurable.aemeasurable

lemma fixed :
    μ = Measure.sum (fun d => ENNReal.ofReal (1/8) • μ.map (branch d)) := by
  ext S hS
  rw [μ,Measure.map_apply chart_cont.measurable hS]
  conv_lhs => rw [D.fixed_point]
  rw [Measure.sum_apply _ (chart_cont.measurable hS),Measure.sum_apply _ hS]
  refine tsum_congr fun d => ?_
  rw [Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply (D.act_continuous d).measurable (chart_cont.measurable hS),
    Measure.map_apply (branch_cont d).measurable hS,
    Measure.map_apply chart_cont.measurable ((branch_cont d).measurable hS),
    ←Set.preimage_comp,←Set.preimage_comp,chart_act]
  rfl

lemma branch_sum (S : Set Plane) (hS : MeasurableSet S) :
    ∑ d, μ.real (branch d ⁻¹' S) = 8 * μ.real S := by
  have he := congrArg (fun ν : Measure Plane => (ν S).toReal) fixed
  dsimp only at he
  rw [Measure.sum_apply _ hS,tsum_fintype,ENNReal.toReal_sum] at he
  · simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1/8 by norm_num),
      Measure.map_apply (branch_cont _).measurable hS,←mul_sum] at he
    simp only [measureReal_def]
    linarith
  · intro d _
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end ParabolicLayers
