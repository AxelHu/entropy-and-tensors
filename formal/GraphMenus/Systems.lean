import GraphMenus.Jung
import GraphMenus.Transfer

/-! Connect the geometric and mixed-cost arguments. Here P and g
are log prices, X and R are log circuit rates; their tensor
interpretations and the hypotheses of the theorem are in the paper. -/
open Finset
namespace GraphMenus
variable {Φ J : Type*} [Fintype J] {k : ℕ} {E : Φ → Type*}
    [∀ φ, PseudoMetricSpace (E φ)] [∀ φ, Nonempty (E φ)]

theorem weighted_transfer (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i)
    (x : ∀ φ, Fin k → E φ) (cn : ∀ φ, CN (E φ))
    {C : (J → ℕ) → ℝ} {P : Φ → ℝ} {g : Φ → J → ℝ}
    {R L c X : ℝ} {D : ℕ → ℕ → ℝ} (hp : ∀ φ, 0 ≤ P φ)
    (star : ∀ φ, ∀ z : E φ, P φ ≤ ∑ i, a i * dist z (x φ i))
    (dual : ∀ φ, ∃ (j : J) (r : Fin k → ℝ), (∀ i, 0 ≤ r i) ∧
      (∀ i l, dist (x φ i) (x φ l) ≤ r i+r l) ∧ (∑ i, a i*r i) ≤ g φ j)
    (hc : 1 ≤ c) (cost : (2-c^2)*(∑ i, a i)^2 ≤ 2*(∑ i, (a i)^2))
    (pos : 0 ≤ R) (mono : Monotone C)
    (rays : ∀ w, Upper (fun n => C (ray w n)) (R*size w))
    (expand : ∀ b n, ∃ v, size v = b*n ∧ D b n ≤ n*L+C v)
    (compare : ∀ m b : ℕ, 0 < m → 0 < b →
      (∀ φ, ∃ j, m*P φ ≤ b*g φ j) → ∀ r, Upper (D b) r → m*X ≤ r) :
    X ≤ c*R := by
  apply menu_transfer hc pos mono rays expand _ compare
  intro φ
  obtain ⟨j,r,hr,hd,hg⟩ := dual φ
  exact ⟨j, (sum_nonneg fun i _ => mul_nonneg (ha i) (hr i)).trans hg,
    (weighted_bound (cn φ) (x φ) a r ha hr hd (hp φ) (star φ) hc cost).trans
      (mul_le_mul_of_nonneg_left hg (le_trans zero_le_one hc))⟩

theorem graph_transfer (hk : 2 ≤ k)
    (x : ∀ φ, Fin k → E φ) (cn : ∀ φ, CN (E φ))
    {C : (J → ℕ) → ℝ} {P : Φ → ℝ} {g : Φ → J → ℝ}
    {R L X : ℝ} {D : ℕ → ℕ → ℝ} (hp : ∀ φ, 0 ≤ P φ)
    (star : ∀ φ, ∀ z : E φ, P φ ≤ ∑ i, dist z (x φ i))
    (dual : ∀ φ, ∃ (j : J) (r : Fin k → ℝ), (∀ i, 0 ≤ r i) ∧
      (∀ i l, dist (x φ i) (x φ l) ≤ r i+r l) ∧ (∑ i, r i) ≤ g φ j)
    (pos : 0 ≤ R) (mono : Monotone C)
    (rays : ∀ w, Upper (fun n => C (ray w n)) (R*size w))
    (expand : ∀ b n, ∃ v, size v = b*n ∧ D b n ≤ n*L+C v)
    (compare : ∀ m b : ℕ, 0 < m → 0 < b →
      (∀ φ, ∃ j, m*P φ ≤ b*g φ j) → ∀ r, Upper (D b) r → m*X ≤ r) :
    X ≤ inflation k*R := by
  refine weighted_transfer (fun _ => 1) (fun _ => zero_le_one) x cn hp
    (by simpa using star) (by simpa using dual) (one_le_inflation hk) ?_ pos mono rays expand compare
  have hv : 2 ≤ Fintype.card (Fin k) := by simpa
  simpa using count_cost hv (fun _ => 1)
end GraphMenus
