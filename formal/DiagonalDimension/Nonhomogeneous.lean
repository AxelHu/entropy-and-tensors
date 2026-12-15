import DiagonalDimension.Euclidean
import DiagonalDimension.Lyapunov

/-! Closed Euclidean balls and the exact nonhomogeneous no-overlap corollary. -/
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

variable [Fintype I] [LinearOrder I]

omit [Fintype I] in
lemma separate_of_strict (h : StrictMono D.chi) : D.Separate := by
  intro i j hij
  by_contra! he
  have hχ : D.chi i = D.chi j :=
    mean_eq _ fun a _ => by rw [he a]
  exact hij (h.injective hχ)

/-- The nonhomogeneous statement, with the even stronger signed-list criterion. -/
theorem capped_dimension (sep : D.Separate) (hm : Monotone D.chi) (ho : D.NoOverlap) :
    ∀ᵐ z ∂D.selfAffine, Tendsto
      (fun r => Real.log (D.selfAffine.real (roundBall z r)) / Real.log r)
      (𝓝[>] 0) (𝓝 (min (Fintype.card I:ℝ) D.conventional)) := by
  rw [←D.capped,←D.free_dim sep ho]
  exact D.euclidean_dimension sep hm

/-- Rapaport, Theorem 1.2, without the homogeneity assumption. -/
theorem nonhomogeneous (hm : StrictMono D.chi) (ho : D.NoOverlap) :
    ∀ᵐ z ∂D.selfAffine, Tendsto
      (fun r => Real.log (D.selfAffine.real (roundBall z r)) / Real.log r)
      (𝓝[>] 0) (𝓝 (min (Fintype.card I:ℝ) D.conventional)) :=
  D.capped_dimension (D.separate_of_strict hm) hm.monotone ho

end DIFS

end DiagonalDimension
