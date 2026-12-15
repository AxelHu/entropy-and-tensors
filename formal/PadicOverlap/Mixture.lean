import PadicOverlap.Sample
import PadicOverlap.Independent
import PadicOverlap.EntropyBound

/-! Independent copies with random parameters: entropy lower bound and compression test. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {B ι G Y : Type*} [Fintype B] [Fintype ι] [DecidableEq ι]
  [Fintype G] [AddCommGroup G] {α : B → Type*} [∀ b, Fintype (α b)]
  (ν : Law B) (μ : ∀ b, Law (α b)) (d g : ∀ b, ℕ → α b → G)

def draw (x : ι → B) : Law (∀ i, α (x i)) :=
  joint (α := fun i => α (x i)) fun i => μ (x i)

def pull (x : ι → B) (i : ι) : ℕ → α (x i) → G := d (x i)

variable (F : ∀ x : ι → B, (∀ i, α (x i)) → Y)

lemma source_sum :
    (∑ x : ι → B, (iid ι ν).p x * ∑ i, (μ (x i)).H id) =
      (Fintype.card ι : ℝ) * ∑ b, ν.p b * (μ b).H id := by
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i : ι, ∑ b, ν.p b * (μ b).H id :=
        sum_congr rfl fun i _ => ν.iid_one (fun b => (μ b).H id) i
    _ = _ := by simp [mul_sum]

/-- The one-sample uncertainty cannot fit a common short list of sum labels
unless errors from independently chosen schedules overlap. -/
theorem sample_loss (A : ℕ → Finset B) (n : ℕ) (δ M ε : ℝ)
    (hd : 0 ≤ δ) (read : readable d n) (predict : predictable d g n)
    (known : ∀ x, preserves (pull d x) (F x) n)
    (sparse : ∀ t < n, ν.mass (A t) ≤ δ)
    (total_error : ∑ t ∈ range n, ∑ b, ν.p b * errors μ d g t b ≤ M)
    (outside : ∑ t ∈ range n, ∑ b ∈ (A t)ᶜ, ν.p b * errors μ d g t b ≤ ε) :
    (Fintype.card ι : ℝ) * (∑ b, ν.p b * (μ b).H id) -
      (∑ x, (iid ι ν).p x * (draw μ x).H (F x)) ≤
      coeff ι G * ((Fintype.card ι : ℝ)^2 * (2*δ*M + 2*ε)) := by
  rw [← source_sum (ι := ι), ← sum_sub_distrib]
  let e := errors μ d g
  let c (x : ι → B) := ∑ t ∈ range n, ∑ i, ∑ j, pair (fun a => e t (x a)) i j
  calc
    _ ≤ ∑ x, (iid ι ν).p x * (coeff ι G * c x) := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ ((iid ι ν).nn x)
      exact independent_loss (α := fun i => α (x i)) (fun i => μ (x i))
        (pull d x) (pull g x) (F x) n (fun i => read (x i))
          (known x) (fun i => predict (x i))
    _ = coeff ι G * ∑ x, (iid ι ν).p x * c x := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ν.iid_cost ι e A n δ M ε (fun _ b => (μ b).mass_nn _) hd sparse total_error outside)
      (by unfold coeff; positivity)

end Law

end PadicOverlap
