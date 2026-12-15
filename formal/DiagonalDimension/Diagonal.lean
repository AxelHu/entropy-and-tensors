import DiagonalDimension.SelfAffine
import DiagonalDimension.LocalLaw

/-! Almost-sure dimension of a Bernoulli self-affine measure with signed diagonal linear parts. -/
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

/-- Equality here means equality of the actual restricted maps as functions. -/
def restrictedMap (S : Finset I) (x : W A n) (i : S) : ℝ → ℝ := D.scalar x i

theorem map_entropy (S : Finset I) :
    Tendsto (fun n : ℕ => (D.law n).H (D.restrictedMap S) / n) atTop (𝓝 (D.R S)) := by
  have he (n : ℕ) : (D.law n).H (D.restrictedMap S) = (D.law n).H (D.restriction S) := by
    refine (D.law n).H_congr fun x y => ?_
    rw [restriction,restriction,Prod.mk.injEq,X,X,keep_iff,keep_iff]
    constructor
    · intro hh
      have hu (i) (hi : i ∈ S) (p : ℝ) :
          D.B x i + D.L x i * p = D.B y i + D.L y i * p :=
        congrFun (congrFun hh ⟨i,hi⟩) p
      constructor <;> intro i hi <;> linarith only [hu i hi 0, hu i hi 1]
    · rintro ⟨hl,hb⟩
      funext i p
      simp only [restrictedMap,scalar,hl i i.2,hb i i.2]
  simp_rw [he]
  exact D.restriction_limit S

variable [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
lemma ordered_cut [inst : DecidableEq I] (S : Finset I) (sep : D.Separate) :
    IsLeast {u : ℝ | ∃ T ⊆ S, u = D.R T + ∑ i ∈ S \ T, D.chi i} (D.s S) := by
  cases Subsingleton.elim (fun i j : I => Classical.propDecidable (i = j)) inst
  exact D.projection_rate S sep

/-- Theorem 1.1, including exact overlaps. R is independently identified by
`map_entropy`. The minimum is attained; all logarithms in this library are natural. -/
theorem diagonal_dimension (sep : D.Separate) (hm : Monotone D.chi) :
    ∃ R s : Finset I → ℝ,
      (∀ S, Tendsto (fun n : ℕ => (D.law n).H (D.restrictedMap S) / n)
        atTop (𝓝 (R S))) ∧
      R ∅ = 0 ∧ s ∅ = 0 ∧
      (∀ S, IsLeast {u : ℝ | ∃ T ⊆ S, u = R T + ∑ i ∈ S \ T, D.chi i} (s S)) ∧
      ∀ᵐ z ∂D.selfAffine, Tendsto (fun r => Real.log (D.selfAffine.real (ball z r)) /
        Real.log r) (𝓝[>] 0) (𝓝 (∑ i, (s (through i) - s (earlier i)) / D.chi i)) :=
  ⟨D.R,D.s,D.map_entropy,D.R_empty,D.s_empty,fun S => D.ordered_cut S sep,
    D.local_law sep hm D.coupling⟩

/-- Capped Lyapunov formula in its cumulative form. -/
def lyap := ∑ i,
  (min D.h (∑ j ∈ through i, D.chi j) - min D.h (∑ j ∈ earlier i, D.chi j)) / D.chi i

lemma free_dim (sep : D.Separate) (ho : D.NoOverlap) : D.dim = D.lyap := by
  simp only [dim,liftAt,D.free_s _ sep ho,lyap]

/-- The no-overlap case needs no quantitative estimate on the distance between maps. -/
theorem lyapunov_dimension (sep : D.Separate) (hm : Monotone D.chi) (ho : D.NoOverlap) :
    ∀ᵐ z ∂D.selfAffine, Tendsto (fun r => Real.log (D.selfAffine.real (ball z r)) /
      Real.log r) (𝓝[>] 0) (𝓝 D.lyap) := by
  rw [←D.free_dim sep ho]
  exact D.local_law sep hm D.coupling

end DIFS

end DiagonalDimension
