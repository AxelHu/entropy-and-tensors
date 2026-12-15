import SimilarityDimension.Sole

/-! Finite coding cylinders control the outer mass of arbitrary point events. -/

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
variable [MeasurableSpace E] [BorelSpace E]

def tube (r : ℝ) (x : E) : Set E :=
  closedBall x (Real.exp (-r)*D.radius)

def touches (S : Set E) (r : ℝ) (x : E) :=
  if ∃ z ∈ S, z ∈ D.tube r x then (1:ℝ) else 0

theorem coupling (n : ℕ) (S : Set E) :
    D.measure.real S ≤ mean (D.law n) (fun x => D.touches S (D.ell x) (D.B x)) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let T (w : W A n) := D.tube (D.ell w) (D.B w)
  let P (w : W A n) := ∃ z ∈ S, z ∈ T w
  let V := univ.filter fun w : W A n => ¬ P w
  let O := (⋃ w ∈ V, T w)ᶜ
  have hm : MeasurableSet O := (MeasurableSet.biUnion (countable_toSet V)
    (fun _ _ => measurableSet_closedBall)).compl
  have hs : S ⊆ O := by
    intro z hz ht
    obtain ⟨w,hw,hw'⟩ := Set.mem_iUnion₂.mp ht
    exact (mem_filter.mp hw).2 ⟨z,hz,hw'⟩
  let U := univ.filter P
  let C (w : W A n) := {ω | initial n ω = w}
  have hC : D.code ⁻¹' O ⊆ ⋃ w ∈ U, C w := by
    intro ω hω
    refine Set.mem_iUnion₂.mpr ⟨initial n ω,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    by_contra h
    refine hω (Set.mem_iUnion₂.mpr ⟨initial n ω,mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩)
    unfold T tube
    rw [mem_closedBall,dist_eq_norm,D.exp_neg_ell]
    exact D.code_tube ω n
  refine (measureReal_mono (μ:=D.measure) hs).trans ?_
  change ((DiagonalDimension.letters D.μ).map D.code).real O ≤ _
  rw [measureReal_def,Measure.map_apply D.code_meas hm,←measureReal_def]
  refine (measureReal_mono hC (measure_ne_top (DiagonalDimension.letters D.μ) _)).trans ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  simp only [U,C,cylinder_law,sum_filter,mean,touches,P,T,mul_ite,mul_one,mul_zero,law]


end SIFS

end SimilarityDimension
