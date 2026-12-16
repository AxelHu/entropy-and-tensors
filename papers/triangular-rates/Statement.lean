import TriangularRates

/-! Independent statements of the finite tests, **not** of the dimension theorem. -/

noncomputable section
namespace CheckTriangularRates
open Finset

def P (q r x : ℝ) := q*x^2/2+r*x

theorem coordinates (a b c u v q r : ℝ) :
    (∀ x y : ℝ, b*y+c*x+v-P q r (a*x+u) =
       b*(y-P q r x)+v-P q r u) ↔
     q*(b-a^2) = 0 ∧ c = a*q*u+(a-b)*r :=
  TriangularRates.conjugacy a b c u v q r

def norm (a b c : ℝ) := a^2+b^2+c^2
def p (x t u v ξ τ ω : ℝ) := 2*ω+(x/2+u)*τ-(t/2+v)*ξ

theorem three_points (x₀ t₀ x₁ t₁ x₂ t₂ : ℝ)
    (ha : (x₁-x₀)*(t₂-t₀)-(x₂-x₀)*(t₁-t₀) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x t : ℝ, x^2 ≤ 1 → t^2 ≤ 1 →
      ∀ ξ τ ω : ℝ, c*norm ξ τ ω ≤
        norm (p x t x₀ t₀ ξ τ ω) (p x t x₁ t₁ ξ τ ω) (p x t x₂ t₂ ξ τ ω) :=
  TriangularRates.uniform_frame x₀ t₀ x₁ t₁ x₂ t₂ ha

theorem two_grids {ι : Type*} {s : Finset ι} {x y : ι → ℝ}
    (hx : ∀ i ∈ s, ∀ j ∈ s, |x i-x j| ≤ 8*|y i-y j|)
    (hy : ∀ i ∈ s, ∀ j ∈ s, 2*|y i-y j| ≤ |x i-x j|)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (u : ℝ) (a b : ℤ → ℝ) :
    ∃ c : ℤ → ℝ, (∑ i ∈ s, w i * (x i-c ⌊x i-u⌋)^2) ≤ 256*
      ((∑ i ∈ s, w i*(y i-a ⌊y i-0⌋)^2) + (∑ i ∈ s, w i*(y i-b ⌊y i-1/2⌋)^2)) :=
  TriangularRates.two_grid hx hy w hw u a b

#print axioms coordinates
#print axioms three_points
#print axioms two_grids

end CheckTriangularRates
