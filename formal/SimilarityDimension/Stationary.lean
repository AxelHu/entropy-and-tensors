import SimilarityDimension.Coding

/-! The coding measure is fixed by the similarity averaging operator. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Metric MeasureTheory Filter Topology

omit [FiniteDimensional ℝ E] in
lemma letter_continuous (a : A) : Continuous (D.letter a) :=
  (D.letter_contracts a).2.continuous

omit [FiniteDimensional ℝ E] in
lemma actWord_lead (a : A) (v : W A n) (x : E) :
    D.F (prepend a v) x = D.letter a (D.F v x) := by
  rw [F,B,L,O,←D.act,F,B,L,O,←D.act]
  simp [prepend,List.ofFn_succ]

lemma code_lead (a : A) (ω : ℕ → A) : D.code (lead a ω) = D.letter a (D.code ω) := by
  have he := (D.code_limit (lead a ω)).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique he ?_
  refine ((D.letter_continuous a).continuousAt.tendsto.comp (D.code_limit ω)).congr' ?_
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,B,List.ofFn_succ,trn]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem fixed_point :
    D.measure = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • D.measure.map (D.letter a)) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  ext S hS
  rw [Measure.sum_apply _ hS]
  have ht : D.measure S = (renew D.μ) (D.code ⁻¹' S) := by
    rw [renew_eq]
    exact Measure.map_apply D.code_meas hS
  rw [ht,renew,Measure.sum_apply _ (D.code_meas hS)]
  refine tsum_congr fun a => ?_
  have hm := (D.letter_continuous a).measurable
  rw [Measure.smul_apply,Measure.smul_apply,Measure.map_apply hm hS,
    Measure.map_apply (measurable_lead _) (D.code_meas hS)]
  have he : lead a ⁻¹' (D.code ⁻¹' S) = D.code ⁻¹' (D.letter a ⁻¹' S) := by
    ext ω
    simp only [Set.mem_preimage,code_lead]
  rw [he]
  exact congrArg (fun p => ENNReal.ofReal (D.μ.p a) • p) (Measure.map_apply D.code_meas (hm hS)).symm


end SIFS

end SimilarityDimension
