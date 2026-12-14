import TwinFiltration.Descend

/-! The telescoping step for arbitrary arity. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  {W : Type*} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution

def height (k t e : ℕ) := t-offset e*k

def delta (e : ℕ) := offset (2*e) - offset e

lemma amount {k : ℕ} (hk : k ≤ 2*u) (e : ℕ) : offset e*k ≤ 4*(u*e) := by
  have s := Nat.mul_le_mul (show offset e ≤ 2*e by unfold offset;omega) hk
  linarith

lemma balance {k : ℕ} (hk : k ≤ 2*u) (he : 2*e ≤ m) (ht : 16*(u*m) ≤ t) :
    height k t e = height k t (2*e) + delta e*k := by
  unfold height delta
  have h₀ : offset e ≤ offset (2*e) := by unfold offset;omega
  have h₁ := (amount hk (2*e)).trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left u he))
  rw [Nat.sub_mul]
  have h₂ := Nat.mul_le_mul_right k h₀
  omega

lemma change_scale {A : Type*} [AddCommGroup A] {B : Submodule ℤ A} {a b b' : A}
    {k : ℕ} (hk : k ≤ 2*u)
    (h : Wide p u m t e B a b) (h' : Wide p u m t (2*e) B a b') :
    p^(delta e) • b ∈ domain p u m (height k t (2*e)) (32*(u*e)) B ∧
    b' ∈ domain p u m (height k t (2*e)) (32*(u*e)) B ∧
    p^(height k t (2*e)+32*(u*e)) • (p^(delta e) • b) =
      p^(height k t (2*e)+32*(u*e)) • b' := by
  have h₀ := amount hk (2*e)
  rw [show u*(2*e) = 2*(u*e) by ring] at h₀
  have eu : u*e ≤ u*(2*e) := Nat.mul_le_mul_left u (by omega)
  refine ⟨(domain p u m (height k t (2*e)) (32*(u*e)) B).nsmul_mem
    (inside h (by unfold height;omega) le_rfl) _,
    inside h' (by unfold height;omega) (by omega),?_⟩
  apply boost (t:=t) _ (by unfold height;omega)
  have eq : offset (2*e) = delta e + offset e := by unfold delta offset;omega
  calc
    _ = p^(delta e) • (p^t • b) := smul_comm _ _ _
    _ = p^t • (p^(offset (2*e)) • a) := by
      rw [←h.agree,eq,pow_add,mul_smul,smul_comm (p^(delta e)) (p^t)]
    _ = _ := h'.agree

lemma step (hz : Vanishes T U) (hk : Fintype.card ι ≤ 2*u) (he : 2*e ≤ m)
    (ht : 16*(u*m) ≤ t) {z : ∀ i, X i}
    (h : ∀ i, Wide p u m t e (U i) (x i) (y i))
    (h' : ∀ i, Wide p u m t (2*e) (U i) (x i) (z i)) :
    p^(height (Fintype.card ι) t e) • T y = p^(height (Fintype.card ι) t (2*e)) • T z := by
  have g (i) := change_scale hk (h i) (h' i)
  rw [balance hk he ht,pow_add,mul_smul,← all_scale]
  exact descend hz hk (fun i => (g i).1) (fun i => (g i).2.1) (fun i => (g i).2.2)

end
end TwinFiltration.Tensor
