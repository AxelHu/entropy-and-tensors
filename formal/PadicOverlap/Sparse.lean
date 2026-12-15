import PadicOverlap.Dictionary
import PadicOverlap.Radix

/-! Sparse masks force low entropy for sources from a short additive dictionary. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {B τ κ G Y : Type*} [Fintype B] [Fintype τ]
  [Fintype κ] [Fintype G] [AddCommGroup G] [AddCommMonoid Y]
  {α : B → Type*} [∀ b, Fintype (α b)] (ν : Law B) (μ : ∀ b, Law (α b))

/-- A single quantitative version of the independent-sample obstruction.
The parameter may contain the index, conditioning data, and extra shift. -/
theorem sparse_dictionary (ι : Type*) [Fintype ι] [DecidableEq ι]
    (d g : ∀ b, ℕ → α b → G) (f : ∀ b, α b → Y) (v : τ → Y) (u : ∀ b, α b → Finset τ)
    (A : ℕ → Finset B) (n : ℕ) (δ M ε : ℝ)
    (hd : 0 ≤ δ) (read : readable d n) (predict : predictable d g n)
    (known : ∀ x : ι → B, preserves (pull d x) (fun y => ∑ i, f (x i) (y i)) n)
    (decode : ∀ b y, f b y = ∑ k ∈ u b y, v k)
    (sparse : ∀ t < n, ν.mass (A t) ≤ δ)
    (total_error : ∑ t ∈ range n, ∑ b, ν.p b * errors μ d g t b ≤ M)
    (outside : ∑ t ∈ range n, ∑ b ∈ (A t)ᶜ, ν.p b * errors μ d g t b ≤ ε) :
    (Fintype.card ι : ℝ) * (∑ b, ν.p b * (μ b).H id) ≤
    (Fintype.card τ : ℝ) * Real.log (Fintype.card ι + 1) +
      coeff ι G * ((Fintype.card ι : ℝ)^2 * (2*δ*M + 2*ε)) := by
  let F (x : ι → B) (y : ∀ i, α (x i)) := ∑ i, f (x i) (y i)
  let C := (Fintype.card τ : ℝ) * Real.log (Fintype.card ι + 1)
  have upper (x : ι → B) : (draw μ x).H (F x) ≤ C :=
    dictionary (ι := ι) (Ω := ∀ i, α (x i)) (draw μ x)
      (fun y i => f (x i) (y i)) v (fun y i => u (x i) (y i))
      (fun y i => decode (x i) (y i))
  have hh : ∑ x, (iid ι ν).p x * (draw μ x).H (F x) ≤ C := by
    calc
      _ ≤ ∑ x, (iid ι ν).p x * C := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (upper x) ((iid ι ν).nn x)
      _ = _ := by rw [← sum_mul, total, one_mul]
  have h := ν.sample_loss μ d g F A n δ M ε hd read predict known sparse total_error outside
  rw [add_comm]
  exact le_trans (sub_le_iff_le_add.mp h) (add_le_add le_rfl hh)

variable {p : ℕ} [NeZero p]

def packed (d : ∀ b, ℕ → α b → κ → ZMod p) (n : ℕ)
    (b : B) (y : α b) (k : κ) : ZMod (p^n) :=
  radix p n (fun j => (d b j y k).val)

/-- Specialization to vector addition modulo a power of any positive radix. -/
theorem sparse_radix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (d g : ∀ b, ℕ → α b → κ → ZMod p) (n : ℕ)
    (v : τ → κ → ZMod (p^n)) (u : ∀ b, α b → Finset τ)
    (A : ℕ → Finset B) (δ M ε : ℝ)
    (hd : 0 ≤ δ) (read : readable d n) (predict : predictable d g n)
    (decode : ∀ b y, packed d n b y = ∑ k ∈ u b y, v k)
    (sparse : ∀ t < n, ν.mass (A t) ≤ δ)
    (total_error : ∑ t ∈ range n, ∑ b, ν.p b * errors μ d g t b ≤ M)
    (outside : ∑ t ∈ range n, ∑ b ∈ (A t)ᶜ, ν.p b * errors μ d g t b ≤ ε) :
    (Fintype.card ι : ℝ) * (∑ b, ν.p b * (μ b).H id) ≤
    (Fintype.card τ : ℝ) * Real.log (Fintype.card ι + 1) +
      coeff ι (κ → ZMod p) * ((Fintype.card ι : ℝ)^2 * (2*δ*M + 2*ε)) := by
  refine ν.sparse_dictionary μ ι d g (packed d n) v u A n δ M ε hd read predict ?_
    decode sparse total_error outside
  intro x
  have h : (fun y : ∀ i, α (x i) => ∑ i, packed d n (x i) (y i)) = packSum (pull d x) n := by
    funext y k
    simp only [sum_apply]
    rfl
  rw [h]
  exact pack_preserves _ _

end Law

end PadicOverlap
