import PadicOverlap.Additive
import PadicOverlap.Loss

/-! Independent digit sources with arbitrary observed sums and arbitrary known carries. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G Y : Type*}
  [AddCommGroup G] [Fintype G] {α : ι → Type*} [∀ i, Fintype (α i)]

def localDigit (d : ∀ i, ℕ → α i → G) (t : ℕ) (x : ∀ i, α i) (i : ι) := d i t (x i)

def failed (d g : ∀ i, ℕ → α i → G) (t : ℕ) (i : ι) :=
  univ.filter fun x : α i => d i t x ≠ g i t x

variable (μ : ∀ i, Law (α i)) (d g : ∀ i, ℕ → α i → G)

def errors (t : ℕ) (i : ι) := (μ i).mass (failed d g t i)

def predictable (n : ℕ) := ∀ i t, t < n → ∀ x y : α i,
    (∀ j < t, d i j x = d i j y) → g i t x = g i t y

def readable (n : ℕ) := ∀ i, ∀ x y : α i, (∀ t < n, d i t x = d i t y) → x = y

def preserves (F : (∀ i, α i) → Y) (n : ℕ) :=
    ∀ t < n, ∀ x y, F x = F y → (∀ j < t, ∀ i, d i j (x i) = d i j (y i)) →
      ∑ i, d i t (x i) = ∑ i, d i t (y i)

omit [AddCommGroup G] [Fintype G] in
lemma misses_eq (t : ℕ) :
    misses (localDigit d) (localDigit g) t = cylinder (failed d g t) := by
  funext i
  ext x
  simp [misses, localDigit, cylinder, failed]

/-- The inequality applies to p-adic digit addition: the sum and all lower digits
determine the sum of the next digits by subtracting the carry. -/
theorem independent_loss (F : (∀ i, α i) → Y) (n : ℕ)
    (readable_d : readable d n) (known : preserves d F n)
    (causal : predictable d g n) :
    (∑ i, (μ i).H id) - (joint μ).H F ≤
      coeff ι G * ∑ t ∈ range n, ∑ i, ∑ j, pair (errors μ d g t) i j := by
  have det : Function.Injective (hist F (localDigit d) n) := by
    intro x y hi
    funext i
    apply readable_d
    exact fun t ht => congrFun ((hist_eq _ _ _ _ _).mp hi |>.2 t ht) i
  have sep (t : ℕ) (_ : t < n) : (joint μ).Apart (misses (localDigit d) (localDigit g) t) := by
    rw [misses_eq]
    apply independent_cylinders
  have hs (t : ℕ) (ht : t < n) (x y) (hh : hist F (localDigit d) t x = hist F (localDigit d) t y) :
      ∑ i, localDigit d t x i = ∑ i, localDigit d t y i := by
    obtain ⟨hf, hl⟩ := (hist_eq _ _ _ _ _).mp hh
    exact known t ht x y hf fun j hj i => congrFun (hl j hj) i
  have hg (t : ℕ) (ht : t < n) (x y) (hh : hist F (localDigit d) t x = hist F (localDigit d) t y) :
      localDigit g t x = localDigit g t y := by
    funext i
    exact causal i t ht _ _ fun j hj => congrFun ((hist_eq _ _ _ _ _).mp hh |>.2 j hj) i
  have h := (joint μ).digit_loss F _ _ n det hs hg sep
  simp only [misses_eq, cylinder_mass, H_product] at h
  exact h

end Law

end PadicOverlap
