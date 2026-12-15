import DiagonalDimension.FloorSum
import DiagonalDimension.IndependentSum

/-! A simultaneous finite entropy test; independent copies do not multiply an overlap deficit. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (μ : Law Ω) (ν : A → Law Γ) (X : Ω → I → ℝ) (Z : A → Γ → I → ℝ)

def gridH (X : Ω → I → ℝ) := μ.H (tags X)

def gridGain (μ : Law Ω) (ρ : Law Γ) (f : Ω → I → ℝ) (g : Γ → I → ℝ) :=
  gridH (indep μ ρ) (join f g) - gridH μ f

theorem gains_add (s : Finset A) :
    gridGain μ (joint ν) X (tally Z s) ≤ fee I (s.card+1) +
      ∑ a ∈ s, (gridGain μ (ν a) X (Z a) + fee I 2) := by
  let Y a := tags (Z a)
  have hh : gridH (indep μ (joint ν)) (join X (tally Z s)) ≤
      plus μ (joint ν) (tags X) (tally Y s) + fee I (s.card+1) :=
    carry_budget (indep μ (joint ν)) (fun p => X p.1) (fun p a => Z a (p.2 a)) s
  have ht : ∑ a ∈ s, (plus μ (ν a) (tags X) (Y a) - μ.H (tags X)) ≤
      ∑ a ∈ s, (gridGain μ (ν a) X (Z a) + fee I 2) := by
    refine sum_le_sum fun a _ => ?_
    unfold gridGain gridH Y
    linarith [box_plus μ X (ν a) (Z a)]
  unfold gridGain
  have hi := sum_diminishing μ ν (tags X) Y s
  unfold gridH at *
  unfold gridGain gridH at ht
  linarith

def deficit (μ : Law Ω) (π : (I → ℤ) →+ (I → ℤ)) (X : Ω → I → ℝ) :=
  gridH μ X - μ.H (fun w => π (tags X w))

theorem projected_gain (ρ : Law Γ) (g : Γ → I → ℝ) (π : (I → ℤ) →+ (I → ℤ)) :
    deficit ρ π g ≤ deficit μ π X + gridGain μ ρ X g + fee I 2 := by
  unfold deficit gridGain gridH
  linarith [box_plus μ X ρ g,projection_gain μ ρ (tags X) (tags g) π]

theorem noise_budget (s : Finset A) (π : (I → ℤ) →+ (I → ℤ)) :
    deficit (joint ν) π (tally Z s) ≤ deficit μ π X + fee I 2 + fee I (s.card+1) +
      ∑ a ∈ s, (gridGain μ (ν a) X (Z a) + fee I 2) := by
  linarith [projected_gain μ X (joint ν) (tally Z s) π,gains_add μ ν X Z s]

end DiagonalDimension
