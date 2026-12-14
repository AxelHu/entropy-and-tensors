import LayerPacking.Band

namespace MixedSubstitution
open BiasCompression LayerPacking Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


def kills (p t : ℕ) (x : X) : Prop := p^t • x = 0

lemma kills.more {s t : ℕ} {x : X} (h : kills p s x) (e : s ≤ t) : kills p t x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  unfold kills at *
  rw [add_comm, pow_add, mul_smul, h, smul_zero]

lemma kills.left (T : Tri X Y Z W) {s : ℕ} {x : X} (h : kills p s x) (y : Y) (z : Z) :
    p^s • T x y z = 0 := by
  simpa using congrArg (fun u => T u y z) (show p^s • x = 0 from h)

lemma kills.middle (T : Tri X Y Z W) {s : ℕ} (x : X) {y : Y} (h : kills p s y) (z : Z) :
    p^s • T x y z = 0 := by
  simpa using congrArg (fun u => T x u z) (show p^s • y = 0 from h)

lemma kills.right (T : Tri X Y Z W) {s : ℕ} (x : X) (y : Y) {z : Z} (h : kills p s z) :
    p^s • T x y z = 0 := by
  simpa using congrArg (fun u => T x y u) (show p^s • z = 0 from h)

/-- A weak condition at a price w, leaving a high multiple as an error. -/
def Good (p t w : ℕ) (A : Submodule ℤ X) (x : X) : Prop :=
  ∃ u ∈ A, ∃ x₀ : X, kills p (t-5*w) x₀ ∧ ∃ x' : X,
    p^w • x = u + x₀ + p^(4*w) • x'

lemma good_of_mem {t w : ℕ} {A : Submodule ℤ X} {x : X} (h : x ∈ A) : Good p t w A x :=
  ⟨_,A.nsmul_mem h (p^w),0,by simp[kills],0,by simp⟩

def Deep (p t w : ℕ) (C : Submodule ℤ Z) (z : Z) : Prop :=
  kills p (t+w) z ∧ ∃ c ∈ C, p^t • z = p^(t-3*w) • c

end
end MixedSubstitution
