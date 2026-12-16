import SlowDirection

/-! Independent external statements for the finite tests only.
The entropy limits and the dimension formula are proved in the manuscript. -/

noncomputable section
namespace CheckSlowDirection
open Finset
variable {ι : Type*}

/-- Use the point itself, then two points reached in at most two steps
under (x,y) ↦ (aᵢ x+uᵢ, rᵢ y+Cᵢ z), keeping z fixed. -/
theorem guards (a u r C : ι → ℝ)
    (ha : ∃ i, a i ≠ 1)
    (hr : ∃ i, r i ≠ 1)
    (hu : ∀ x : ℝ, ∃ i, u i+a i*x ≠ x)
    (hc : ∀ y : ℝ, ∃ i, C i+r i*y ≠ y)
    (hne : ∃ i, r i ≠ a i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y z : ℝ, 1 ≤ |y| + |z| →
       let X i := u i+a i*x-x
       let Y i := C i*z+r i*y-y
       ∃ i j, ε ≤ |X i*Y j-X j*Y i| ∨
              ε ≤ |X i*(Y j+r j*Y i)-(X j+a j*X i)*Y i| :=
  SlowDirection.short_triangle a u r C ha hr hu hc hne

theorem probes (u v : ℝ) (hne : u ≠ v) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (s : Finset ι) (w A B : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → ∀ t z : ℝ, (t-u)^2 ≤ σ → (z-v)^2 ≤ σ →
        σ * (∑ i ∈ s, w i*(A i^2+B i^2)) ≤
        (∑ i ∈ s, w i*(A i+t*B i)^2)+(∑ i ∈ s, w i*(A i+z*B i)^2) := by
  obtain ⟨σ,hσ,H⟩ := SlowDirection.separated_probes (ι := ι) u v hne
  refine ⟨σ,hσ,?_⟩
  intro s w A B hw t z ht hz
  exact (H s w A B hw).trans (add_le_add (SlowDirection.lower_probe s w A B hw u σ t ht)
    (SlowDirection.lower_probe s w A B hw v σ z hz))

def orbit (U V Q : ℕ → ℝ) (p : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => p
  | n+1 => let q := orbit U V Q p n
           (q.1 + U n, q.2 + V n + Q n*q.1)

theorem accumulated_shear {θ r : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (hr : 0 ≤ r)
    {U Q : ℕ → ℝ} (V : ℕ → ℝ)
    (hu : ∀ j, |U j| ≤ r) (hq : ∀ j, |Q j| ≤ r*θ^j)
    (p : ℝ × ℝ) (n : ℕ) :
    |∑ j ∈ range n, Q j| ≤ r/(1-θ) ∧
    |(orbit U V Q p n).2 - (p.2 + (∑ j ∈ range n, V j) +
       (∑ j ∈ range n, Q j)*p.1)| ≤ r^2*θ/(1-θ)^2 := by
  have h : orbit U V Q p n = SlowDirection.changes U V Q p n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [orbit,SlowDirection.changes,ih]; rfl
  rw [h]
  exact SlowDirection.ordered_cap hθ hθ' hr V hu hq p n

#print axioms guards
#print axioms probes
#print axioms accumulated_shear

end CheckSlowDirection
