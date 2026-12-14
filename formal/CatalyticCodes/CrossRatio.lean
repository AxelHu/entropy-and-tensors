import Mathlib.Algebra.Field.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Logic.Function.Basic

/-! # Four-corner ratios of multipartite coefficients

A coefficient-ratio calculation in dependent coordinates. It retains only
factors depending on both varied sites, and is insensitive to arbitrary
nonzero one-site weights.
-/

open scoped BigOperators
namespace CatalyticCodes.CrossRatio

variable {I : Type*} [DecidableEq I] {A : I → Type*} {K : Type*} [Field K]

/-- Vary only the displayed sites in the given background word. -/
def patch (w : ∀ i, A i) (i j : I) (x : A i) (y : A j) : ∀ k, A k :=
  Function.update (Function.update w i x) j y

@[simp] theorem patch_left (w : ∀ i, A i) {i j : I} (h : i ≠ j) (x : A i) (y : A j) :
    patch w i j x y i = x := by simp [patch, h]

@[simp] theorem patch_right (w : ∀ i, A i) (i j : I) (x : A i) (y : A j) :
    patch w i j x y j = y := by simp [patch]

theorem patch_other (w : ∀ i, A i) {i j k : I} (hi : k ≠ i) (hj : k ≠ j)
    (x : A i) (y : A j) : patch w i j x y k = w k := by simp [patch, hi, hj]

/-- Opposite-corner products, using the field convention for division by zero. -/
def cross (f : (∀ i, A i) → K) (w : ∀ i, A i) (i j : I)
    (x x₀ : A i) (y y₀ : A j) : K :=
  (f (patch w i j x y) * f (patch w i j x₀ y₀)) /
    (f (patch w i j x y₀) * f (patch w i j x₀ y))

theorem cross_mul (f g : (∀ i, A i) → K) (w : ∀ i, A i) (i j : I)
    (x x₀ : A i) (y y₀ : A j) :
    cross (fun u => f u * g u) w i j x x₀ y y₀ =
      cross f w i j x x₀ y y₀ * cross g w i j x x₀ y y₀ := by
  unfold cross
  rw [← mul_div_mul_comm]
  congr 1 <;> dsimp only <;> ac_rfl

theorem cross_comp_values {B : I → Type*} (e : ∀ i, A i → B i)
    (f : (∀ i, B i) → K) (w : ∀ i, A i) (i j : I)
    (x x₀ : A i) (y y₀ : A j) :
    cross (fun u => f (fun k => e k (u k))) w i j x x₀ y y₀ =
      cross f (fun k => e k (w k)) i j (e i x) (e i x₀) (e j y) (e j y₀) := by
  have hp (u : A i) (v : A j) :
      (fun k => e k (patch w i j u v k)) =
      patch (fun k => e k (w k)) i j (e i u) (e j v) := by
    funext k
    by_cases hj : k = j
    · subst k; simp
    by_cases hi : k = i
    · subst k; simp [hj]
    rw [patch_other _ hi hj, patch_other _ hi hj]
  simp only [cross, hp]

theorem cross_prod {L : Type*} (s : Finset L) (f : L → (∀ i, A i) → K)
    (w : ∀ i, A i) (i j : I) (x x₀ : A i) (y y₀ : A j) :
    cross (fun u => ∏ l ∈ s, f l u) w i j x x₀ y y₀ =
      ∏ l ∈ s, cross (f l) w i j x x₀ y y₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cross]
  | @insert l s hl ih =>
    simp only [Finset.prod_insert hl, cross_mul, ih]

theorem cross_ignore_left (f : (∀ i, A i) → K) (w : ∀ i, A i) (i j : I)
    (x x₀ : A i) (y y₀ : A j) (nz : ∀ u, f u ≠ 0)
    (h : ∀ v, f (patch w i j x v) = f (patch w i j x₀ v)) :
    cross f w i j x x₀ y y₀ = 1 := by
  unfold cross
  rw [h y, h y₀, mul_comm (f (patch w i j x₀ y)) (f (patch w i j x₀ y₀))]
  exact div_self (mul_ne_zero (nz _) (nz _))

theorem cross_ignore_right (f : (∀ i, A i) → K) (w : ∀ i, A i) (i j : I)
    (x x₀ : A i) (y y₀ : A j) (nz : ∀ u, f u ≠ 0)
    (h : ∀ u, f (patch w i j u y) = f (patch w i j u y₀)) :
    cross f w i j x x₀ y y₀ = 1 := by
  unfold cross
  rw [h x, h x₀]
  exact div_self (mul_ne_zero (nz _) (nz _))

theorem cross_site (f : ∀ k, A k → K) (hf : ∀ k x, f k x ≠ 0)
    (w : ∀ i, A i) {i j : I} (h : i ≠ j) (k : I)
    (x x₀ : A i) (y y₀ : A j) :
    cross (fun u => f k (u k)) w i j x x₀ y y₀ = 1 := by
  by_cases hj : k = j
  · subst k
    exact cross_ignore_left _ w i j x x₀ y y₀ (fun _ => hf _ _) (fun _ => by simp)
  apply cross_ignore_right _ w i j x x₀ y y₀ (fun _ => hf _ _)
  intro z
  by_cases hi : k = i
  · subst k; simp [h]
  rw [patch_other _ hi hj, patch_other _ hi hj]

variable [Fintype I]

theorem cross_weights (f : ∀ k, A k → K) (hf : ∀ k x, f k x ≠ 0)
    (w : ∀ i, A i) {i j : I} (h : i ≠ j) (x x₀ : A i) (y y₀ : A j) :
    cross (fun u => ∏ k, f k (u k)) w i j x x₀ y y₀ = 1 := by
  rw [cross_prod]
  simp [cross_site f hf w h]

end CatalyticCodes.CrossRatio
