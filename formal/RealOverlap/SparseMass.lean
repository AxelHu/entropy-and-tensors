import RealOverlap.Multiplicity
import PadicOverlap.Mixture

/-! Combining a scale-overlap estimate with repeated-entry descriptions and sparse marks. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {B τ Y : Type*} [Fintype B] [Fintype τ] [DecidableEq τ]
  [AddCommMonoid Y] {α : B → Type*} [∀ b, Fintype (α b)]
  (ν : Law B) (μ : ∀ b, Law (α b))

/-- The finite independent-sampling step. The hypothesis 'loss' is the
scale-overlap estimate for fixed parameters, not assumed unconditionally.
The list budget controls total multiplicity rather than distinct entries. -/
theorem sparse_mass (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : ∀ b, α b → Y) (v : τ → Y) (u : ∀ b, α b → τ → ℕ) (L : ℕ)
    (e : ℕ → B → ℝ) (A : ℕ → Finset B) (n : ℕ) (δ M ε C : ℝ)
    (hd : 0 ≤ δ) (hc : 0 ≤ C) (hn : ∀ t b, 0 ≤ e t b)
    (decode : ∀ b z, f b z = ∑ t, u b z t • v t)
    (budget : ∀ b z, ∑ t, u b z t ≤ L)
    (loss : ∀ x : ι → B, (∑ i, (μ (x i)).H id) -
      (draw μ x).H (fun z => ∑ i, f (x i) (z i)) ≤
      C * (1 + ∑ t ∈ range n, ∑ i, ∑ j, pair (fun a => e t (x a)) i j))
    (sparse : ∀ t < n, ν.mass (A t) ≤ δ)
    (total_error : ∑ t ∈ range n, ∑ b, ν.p b * e t b ≤ M)
    (outside : ∑ t ∈ range n, ∑ b ∈ (A t)ᶜ, ν.p b * e t b ≤ ε) :
    (Fintype.card ι : ℝ) * (∑ b, ν.p b * (μ b).H id) ≤
    (Fintype.card τ : ℝ) * Real.log (Fintype.card ι + 1) + L +
      C * (1 + (Fintype.card ι : ℝ)^2 * (2*δ*M + 2*ε)) := by
  let cost (x : ι → B) := ∑ t ∈ range n, ∑ i, ∑ j, pair (fun a => e t (x a)) i j
  let K := (Fintype.card τ : ℝ) * Real.log (Fintype.card ι + 1) + L
  have hx (x : ι → B) : (∑ i, (μ (x i)).H id) ≤ K + C + C * cost x := by
    have hh := mass_dictionary (ι := ι) (Ω := ∀ i, α (x i)) (draw μ x)
      (fun z i => f (x i) (z i)) v (fun z i => u (x i) (z i)) L
      (fun z i => decode (x i) (z i)) (fun z i => budget (x i) (z i))
    change (draw μ x).H (fun z => ∑ i, f (x i) (z i)) ≤ K at hh
    have h := loss x
    change _ ≤ C * (1 + cost x) at h
    linarith
  rw [← source_sum (ι := ι)]
  calc
    _ ≤ ∑ x, (iid ι ν).p x * (K + C + C * cost x) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) ((iid ι ν).nn x)
    _ = K + C + C * ∑ x, (iid ι ν).p x * cost x := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, total, one_mul]
      rw [mul_sum]
      exact congrArg (K + C + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    _ ≤ K + C + C * ((Fintype.card ι : ℝ)^2 * (2*δ*M + 2*ε)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (ν.iid_cost ι e A n δ M ε hn hd sparse total_error outside) hc)
    _ = _ := by unfold K; ring

end RealOverlap
