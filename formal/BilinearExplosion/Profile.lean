import BilinearExplosion.Spectrum

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

open Finset
open scoped Classical
variable {D : Finset ℝ} {n : ℝ → ℕ} {κ : ℝ → ℝ}

def unit (x : ℝ) := x*(1-x)

def debit (x y : ℝ) := if y < x then unit x+y*(x-y) else 0

def activity (D : Finset ℝ) (n : ℝ → ℕ) := ∑ x ∈ D, (n x:ℝ) * unit x

def toll (D : Finset ℝ) (n : ℝ → ℕ) :=
  ∑ x ∈ D, ∑ y ∈ D, (n x:ℝ)*(n y:ℝ)*debit x y

/-- A finite list of distinct slopes, their horizontal multiplicities,
the combined ranks on each class and both normalized witness estimates. -/
structure Profile (l β d s : ℝ) (D : Finset ℝ) (n : ℝ → ℕ)
    (κ : ℝ → ℝ) (F b k K φ : ℝ) : Prop where
  width : (l = 2 ∧ β = 1/2) ∨ l = 3 ∨ l = 4 ∨ 5 ≤ l
  parity : β = 1/2 ∨ β = 1
  nonneg : 0 ≤ d
  mass : s = l-d
  enough : β ≤ s
  live : ∀ x ∈ D, 1 ≤ n x
  lower : ∀ x ∈ D, 0 ≤ x
  upper : ∀ x ∈ D, x ≤ 1
  length : ∑ x ∈ D, (n x:ℝ) = l
  total : ∑ x ∈ D, (n x:ℝ)*x = s
  F0 : 0 ≤ F
  k0 : 0 ≤ k
  K0 : 0 ≤ K
  K1 : K ≤ l+1
  variance : 2*F ≤ (l+1)*d^2/l + ∑ x ∈ D, (n x:ℝ)*(x-s/l)^2
  scalar : ∀ x ∈ D, 2*F ≤ (d+1-x)*k
  rank0 : ∀ x ∈ D, 0 ≤ κ x
  rank1 : ∀ x ∈ D, κ x ≤ (n x:ℝ)*x
  rank : (∑ x ∈ D, κ x) ≤ K
  joint : 2*b ≤ ∑ x ∈ D, x * κ x
  primary : φ ≤ β*activity D n - toll D n
  primal : φ ≤ base l β d + (2*l-2*β-1)*F + scalarTerm l d k
  dual : φ ≤ -s*(s-β) + (2*l-2*β-1)*b + dualTerm l d K

lemma charge_pair (hx : y ≤ 1) (hy : 0 ≤ y) (he : x ≠ y) :
    unit x ≤ debit x y + debit y x := by
  rcases lt_or_gt_of_ne he with h|h
  · rw [debit,debit,if_pos h,if_neg h.not_gt]
    unfold unit
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hx)]
  rw [debit,debit,if_neg h.not_gt,if_pos h]
  linarith only [mul_nonneg hy (sub_nonneg.mpr h.le)]


end BilinearExplosion.Peak
end
