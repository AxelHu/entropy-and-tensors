import DiagonalDimension.LiveWords
import DiagonalDimension.HausdorffDimension

/-! A fixed-point formulation of the nonhomogeneous diagonal measure theorem, allowing zero weights. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

variable (μ : Law A)

variable [Fintype I] [LinearOrder I]
variable (r b : A → I → ℝ)

def lyapunov (H : ℝ) (χ : I → ℝ) : ℝ :=
  let past := univ.filter fun i => H < ∑ j ∈ DIFS.through i, χ j
  if he : past.Nonempty then
    let i := past.min' he
    (DIFS.earlier i).card + (H - ∑ j ∈ DIFS.earlier i, χ j)/χ i
  else (Fintype.card I:ℝ) * H / ∑ j, χ j

lemma standard_eq (D : DIFS A I) : D.conventional = lyapunov D.h D.chi := rfl

/-- No homogeneity, strict positivity of the letter weights, separation rate or
implicit dimension hypotheses. Coordinates are in strictly increasing Lyapunov
order. The measure is specified by the self-affinity equation alone. -/
theorem rapaport_nonhomogeneous
    (hp : ∀ a i, 0 < |r a i|) (hc : ∀ a i, |r a i| < 1)
    (ho : ∀ (n : ℕ) (i : I), Function.Injective (affineWord (n:=n) r b i))
    (hm : StrictMono (exponents μ r))
    (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν]
    (hv : ν = Measure.sum (fun a => ENNReal.ofReal (μ.p a) • ν.map (fun x => b a + r a * x))) :
    let δ := min (Fintype.card I:ℝ) (lyapunov (letterEntropy μ) (exponents μ r))
    (∀ᵐ z ∂ν, Tendsto (fun s => Real.log (ν.real (roundBall z s)) / Real.log s)
      (𝓝[>] 0) (𝓝 δ)) ∧
    IsLeast {u | ∃ T : Set (I → ℝ), MeasurableSet T ∧ ν Tᶜ = 0 ∧ u = dimH T}
      (ENNReal.ofReal δ) := by
  let D := positiveSystem μ r b hp hc
  have hs : StrictMono D.chi := by rw [show D.chi = _ from system_chi μ r b hp hc]; exact hm
  have hno := free_live μ r b hp hc ho
  have h := And.intro (D.nonhomogeneous hs hno) (D.nonhomogeneous_hausdorff hs hno)
  rw [standard_eq, show D.h = _ from system_entropy μ r b hp hc,
    show D.chi = _ from system_chi μ r b hp hc] at h
  rw [system_fixed μ r b hp hc ν hv]
  exact h

end DiagonalDimension
