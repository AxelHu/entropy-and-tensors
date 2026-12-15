import SpectralResidue.Axes
import SpectralResidue.Kernel

/-! Two distinct complementary pairings of the nonzero evaluation sites. -/
namespace SpectralResidue.Five
open Finset
open scoped BigOperators ComplexConjugate
abbrev V (k : ℕ) := Block 5 k
abbrev PairSpace (k : ℕ) := V k × (V k × V k) × (V k × V k)
variable {k : ℕ}

def readAt (r : ZMod 5) (x : V k) (u : V k × V k) : V k :=
  fun i ↦ x i + r * u.1 i + r^2 * u.2 i

def shift (s t : V k) : PairSpace k ≃ PairSpace k :=
  Equiv.addRight (s+t, (s-t, -(s+s)-(t+t)), ((s+s)-(t+t), (s+s)+(t+t)))

lemma vanish (r : ZMod 5) (hr : r ≠ 0) :
    (1+r-2*r^2 = 0 ∨ 1-r-2*r^2 = 0) ∧
    (1+2*r+2*r^2 = 0 ∨ 1-2*r+2*r^2 = 0) := by
  revert r
  decide

lemma single_axis (g : V k → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (x : V k)
    (a b : ZMod 5) (hab : a = 0 ∨ b = 0) :
    SingleAxis fun s t : V k ↦ g (fun i ↦ x i + a * s i + b * t i) := by
  refine ⟨fun _ _ ↦ hg _, ?_⟩
  rcases hab with ha|hb
  · right; simp [ha]
  · left; simp [hb]

lemma left_axis (g : V k → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (w : PairSpace k)
    (r : ZMod 5) (hr : r ≠ 0) :
    SingleAxis fun s t ↦ g (readAt r (shift s t w).1 (shift s t w).2.1) := by
  convert single_axis g hg (readAt r w.1 w.2.1) _ _ (vanish r hr).1 using 1
  funext s t
  congr 1
  funext i
  simp [readAt, shift]
  ring

lemma right_axis (g : V k → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (w : PairSpace k)
    (r : ZMod 5) (hr : r ≠ 0) :
    SingleAxis fun s t ↦ conj (g (readAt r (shift s t w).1 (shift s t w).2.2)) := by
  convert single_axis (fun x ↦ conj (g x)) (by simpa using hg)
    (readAt r w.1 w.2.2) _ _ (vanish r hr).2 using 1
  funext s t
  congr 2
  funext i
  simp [readAt, shift]
  ring

end SpectralResidue.Five
