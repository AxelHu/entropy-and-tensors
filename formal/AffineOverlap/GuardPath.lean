import AffineOverlap.Matrix
import AffineOverlap.Activation

/-! From an actual family of words to a finite, noncommutative pathwise estimate. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {E Ω K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype Ω]

def probes {ι : Type*} (g : ι → Op E) (M : ℕ → Op E) (X : Ω → E)
    (j : ℕ) (i : ι) (x : Ω) : E := M j (g i (X x))

omit [FiniteDimensional ℝ E] [Fintype Ω] in
lemma probes_sq {ι : Type*} [Fintype ι] (g : ι → Op E) (M : ℕ → Op E) (X : Ω → E)
    (j : ℕ) (x y : Ω) :
    sqDist (probes g M X j) x y = guardEnergy g (M j) (X x - X y) := by
  simp [sqDist,probes,guardEnergy]

/-- A finite set of actual probes works for every right-extension path.
The observation at each step may be any partition of unit diameter
in the orbit distance. It need not refine earlier observations.
All distances and squared distances are independent-pair quantities. -/
theorem guarded_path (H : Submonoid (Op E)) :
    ∃ B : Set (hull H), ∃ _ : Fintype B, ∃ g : B → Op E, ∃ C : ℝ,
      0 ≤ C ∧ (∀ i, g i ∈ H) ∧
      (∀ (M : Op E) (x : E), guardEnergy g M x = 0 → M x = 0) ∧
      ∀ (M P Q : ℕ → Op E) (X : Ω → E) (ν : Law Ω) (key : ℕ → Ω → K)
        (a n : ℕ) (p : B → ℝ) (c : ℝ),
        (∀ j, P j ∈ H) → (∀ j, Q j * P j = 1) → (∀ j, P j * Q j = 1) →
        (∀ j, M (j+1) = M j * P j) → (∀ j, 4*C*‖Q j‖^2 ≤ 1) →
        0 ≤ c → (∀ i, c ≤ p i) → (∀ i, p i ≤ 1) →
        (∀ j < n, ∀ x y, key j x = key j y → sqDist (probes g M X j) x y ≤ 1) →
        let total := ∑ j ∈ range n, activated (common ν key j) (probes g M X j) p
        total ≤ budget 0 * rate ν ∧
          c * (∑ j ∈ range n, (common ν key j).avg
            (fun x y => Real.sqrt (sqDist (probes g M X j) x y))) ≤
            c * (budget a * rate ν) + 2^a * total := by
  obtain ⟨B,inst,g,C,hC,hg,hz,h⟩ := matrix_guard H
  refine ⟨B,inst,g,C,hC,hg,hz,?_⟩
  intro M P Q X ν key a n p c hP hQ hPQ hM hc' hc hp hq hd
  have hx j x y : 4*sqDist (probes g M X j) x y ≤ sqDist (probes g M X (j+1)) x y := by
    rw [probes_sq,probes_sq,hM j]
    have ha := (h (M j) (P j) (Q j) (X x - X y) (hP j) (hQ j) (hPQ j)).2
    refine (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [←mul_assoc, ←mul_assoc]
    exact mul_le_of_le_one_left (sum_nonneg (fun _ _ => sq_nonneg _)) (hc' j)
  exact active_bounds (probes g M X) hx key ν a n p c hc hp hq hd

end AffineOverlap
