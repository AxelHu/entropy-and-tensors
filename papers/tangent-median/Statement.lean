import TangentMedian

/-!
Standalone scope check; the library does not import this file.
This is a statement about real functions and prices. The deductions
from CAT(0) spectral theory and the rank interpretation are in the paper,
not assumptions disguised in library-defined tensor operations.
-/
open Set
namespace TangentMedianAudit

theorem odd {m : ℕ} {D H : ℝ} (f : Fin (2*m+1) → ℝ → ℝ)
    (length : 0 ≤ D ∧ D ≤ 1)
    (positive : ∀ i, ∀ t ∈ Icc 0 D, 0 ≤ f i t)
    (lipschitz : ∀ i, ∀ t ∈ Icc 0 D, ∀ z ∈ Icc 0 D, f i t ≤ f i z + |t-z|)
    (diameter : ∀ i, f i 0 ≤ D ∧ f i D ≤ D)
    (copositive : ∀ i, ∀ θ ∈ Icc (0:ℝ) 1,
      (1-θ)*D+θ*f i D+θ*(1-θ)*f i 0 ≤ 1 ∧ (1-θ)*D+θ*f i 0+θ*(1-θ)*f i D ≤ 1)
    (dense : ∀ i, ∀ l r : ℝ, 0 ≤ l → l < r → r ≤ D →
      ∃ t ∈ Ioo l r, ∃ u a b : ℝ,
        u^2 ≤ f i t ^ 2 ∧ 0 ≤ a ∧ 0 ≤ b ∧
        a^2 = f i t ^ 2 + t^2 - 2*t*u ∧
        b^2 = f i t ^ 2 + (D-t)^2 + 2*(D-t)*u ∧
        D + a + b ≤ 2 ∧
        ∀ z ∈ Icc 0 D, f i t ^ 2 + (z-t)^2 + 2*(z-t)*u ≤ f i z ^ 2)
    (segment : ∀ t ∈ Icc 0 D, H ≤ ∑ i, f i t)
    (barycentric : H ≤ (2*(m:ℝ)+1)*(1/2-(1-D)/4)) :
    H ≤ m + (9/2)/(2*(m:ℝ)+1) := by
  apply TangentMedian.odd_upper m f _ diameter segment barycentric
  exact fun i => ⟨length.1,length.2,positive i,lipschitz i,
    fun θ h => (copositive i θ h).1,fun θ h => (copositive i θ h).2,dense i⟩

#print axioms odd
end TangentMedianAudit
