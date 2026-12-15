import DiagonalDimension.Renew
import DiagonalDimension.SelfAffine

/-! The coding measure is a fixed point of the affine averaging operator. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

def act (a : A) (x : I → ℝ) := D.b a + D.r a * x

lemma act_continuous (a : A) : Continuous (D.act a) :=
  continuous_const.add (continuous_const.mul continuous_id)

variable [Fintype I]

lemma code_lead (a : A) (ω : ℕ → A) : D.code (lead a ω) = D.act a (D.code ω) := by
  have he := (D.code_limit (lead a ω)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique he ?_
  refine ((D.act_continuous a).continuousAt.tendsto.comp (D.code_limit ω)).congr' ?_
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,B_cons]
  rfl

theorem fixed_point :
    D.selfAffine = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • D.selfAffine.map (D.act a)) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  ext S hS
  rw [Measure.sum_apply _ hS]
  have ht : D.selfAffine S = (renew D.μ) (D.code ⁻¹' S) := by
    rw [renew_eq]
    exact Measure.map_apply D.code_meas hS
  rw [ht,renew,Measure.sum_apply _ (D.code_meas hS)]
  refine tsum_congr fun a => ?_
  have hm := (D.act_continuous a).measurable
  rw [Measure.smul_apply,Measure.smul_apply,Measure.map_apply hm hS,
    Measure.map_apply (measurable_lead _) (D.code_meas hS)]
  have he : lead a ⁻¹' (D.code ⁻¹' S) = D.code ⁻¹' (D.act a ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage,code_lead]
  rw [he]
  exact congrArg (fun p => ENNReal.ofReal (D.μ.p a) • p) (Measure.map_apply D.code_meas (hm hS)).symm

end DIFS

end DiagonalDimension
