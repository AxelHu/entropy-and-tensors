import DiagonalDimension.Bernoulli

/-! The canonical self-affine measure satisfies every finite prefix coupling. -/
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

variable [Fintype I] {R : ℕ} {ν : Measure (I → ℝ)}

lemma tube_meas (R : ℕ) (l b : I → ℝ) : MeasurableSet (tube R l b) := by
  have he : tube R l b = ⋂ i, {z : I → ℝ | |z i-b i| ≤ (R:ℝ)*|l i|} := by
    ext; simp [tube]
  rw [he]
  exact (isClosed_iInter (fun i => isClosed_le
    ((continuous_apply i).sub continuous_const).abs continuous_const)).measurableSet

section
variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem coupling_map : D.Coupled D.radius ((letters D.μ).map D.code) := by
  let ν := (letters D.μ).map D.code
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map D.code_meas.aemeasurable
  intro n E
  let P (w : W A n) := sees D.radius E (D.L w) (D.B w)
  let T (w : W A n) := tube D.radius (D.L w) (D.B w)
  let V := univ.filter fun w : W A n => ¬ P w
  let O := (⋃ w ∈ V, T w)ᶜ
  have hm : MeasurableSet O := (MeasurableSet.biUnion (countable_toSet V)
    (fun _ _ => tube_meas _ _ _)).compl
  have hs : E ⊆ O := by
    intro z hz ht
    obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp ht
    exact (mem_filter.mp hw).2 ⟨z,hz,hw'⟩
  let U := univ.filter P
  let B (w : W A n) := {ω | initial n ω = w}
  have hC : D.code ⁻¹' O ⊆ ⋃ w ∈ U, B w := by
    intro ω hω
    refine Set.mem_iUnion₂.mpr ⟨initial n ω,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    by_contra h
    exact hω (Set.mem_iUnion₂.mpr ⟨initial n ω,mem_filter.mpr ⟨mem_univ _,h⟩,D.code_tube ω n⟩)
  refine (measureReal_mono (μ:=ν) hs).trans ?_
  rw [measureReal_def,Measure.map_apply D.code_meas hm,←measureReal_def]
  refine (measureReal_mono hC (measure_ne_top (letters D.μ) _)).trans ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  simp only [U,B,cylinder_law,sum_filter,mean,pairEval,pulse,P,mul_ite,mul_one,mul_zero,law]

end

/-- Pushforward of independent letters under the infinite affine coding map. -/
def selfAffine : Measure (I → ℝ) :=
  letI : MeasurableSpace A := ⊤
  (letters D.μ).map D.code

instance selfAffine_prob : IsProbabilityMeasure D.selfAffine := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  exact Measure.isProbabilityMeasure_map D.code_meas.aemeasurable

lemma coupling : D.Coupled D.radius D.selfAffine := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  exact D.coupling_map

end DIFS

end DiagonalDimension
