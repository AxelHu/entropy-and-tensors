import PrefixColours.Product
import PrefixColours.Holes

/-! Plain zero-based formulations: only the non-diagonal cells are constrained in the lower bound. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

variable {α : Type*} [DecidableEq α]

def square₀ (N : ℕ) := ((range N) ×ˢ (range N)).filter fun e => e.1 ≠ e.2
def seen (C : ℕ → ℕ → α) (N : ℕ) := (square₀ N).image (fun e => C e.1 e.2)
def shift (C : ℕ → ℕ → α) (e : ℕ × ℕ) := C (e.1-1) (e.2-1)

lemma seen_eq (C : ℕ → ℕ → α) (N : ℕ) : seen C N = symbols (shift C) N := by
  ext x
  rw [seen,symbols,mem_image,mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,he,rfl⟩
    simp only [square₀,mem_filter,mem_product,mem_range] at he
    refine ⟨(i+1,j+1),?_,by simp [shift]⟩
    simp only [square_mem,pts,mem_Ico]
    omega
  · rintro ⟨⟨i,j⟩,he,rfl⟩
    simp only [square_mem,pts,mem_Ico] at he
    refine ⟨(i-1,j-1),?_,rfl⟩
    simp only [square₀,mem_filter,mem_product,mem_range]
    omega

omit [DecidableEq α] in
lemma shift_separate (C : ℕ → ℕ → α)
    (hr : ∀ i j k, i ≠ j → i ≠ k → C i j = C i k → j = k)
    (hc : ∀ i j k, i ≠ j → i ≠ k → C j i = C k i → j = k) :
    separate (shift C) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ hi hj hij hk hl hkl he
  change C (i-1) (j-1) = C (k-1) (l-1) at he
  change 0 < i at hi
  change 0 < j at hj
  change 0 < k at hk
  change 0 < l at hl
  change i ≠ j at hij
  change k ≠ l at hkl
  constructor
  · intro h
    change i = k at h
    subst k
    have h' := hr _ _ _ (by omega) (by omega) he
    rw [show j = l by omega]
  · intro h
    change j = l at h
    subst l
    have h' := hc _ _ _ (by omega) (by omega) he
    rw [show i = k by omega]

theorem lower (C : ℕ → ℕ → α)
    (hr : ∀ i j k, i ≠ j → i ≠ k → C i j = C i k → j = k)
    (hc : ∀ i j k, i ≠ j → i ≠ k → C j i = C k i → j = k)
    (r : ℝ) (h : r < Real.sqrt 2) (N : ℕ) : ∃ n ≥ N, r*n < ((seen C n).card : ℝ) := by
  simp only [seen_eq]
  exact arbitrarily_large (shift_separate C hr hc) r h N

theorem upper :
    ∃ C : ℕ → ℕ → ℕ, (∀ i j, C i j = C j i) ∧ (∀ i j, C i (C i j) = j) ∧
      (∀ n i j, i < n → j < n → C i j < Nat.sqrt (2*n^2)) ∧
      (∀ n, (seen C n).card ≤ Nat.sqrt (2*n^2)) := by
  refine ⟨colour,colour_symm,colour_cancel,fun _ _ _ hi hj => colour_bound hi hj,?_⟩
  intro n
  rw [← card_range (Nat.sqrt (2*n^2))]
  apply card_le_card
  rintro x hx
  obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp hx
  simp only [square₀,mem_filter,mem_product,mem_range] at he
  exact mem_range.mpr (colour_bound he.1.1 he.1.2)

end PrefixColours
