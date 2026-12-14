import SlidingPencil.Generate

/-! Find one common point at which surviving generators on both sides are cheap. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y]

lemma joint_rate (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y)
    (A : Submodule ℤ X) (B : Submodule ℤ Y) (k h : ℕ)
    (e : cod p A + cod p B < 2^h) :
    ∃ q ≤ k*h, (k:ℝ) * (dropP p (depth p q A) + dropP p (depth p q B)) ≤
                 cod p (depth p q A) + cod p (depth p q B) := by
  induction h generalizing A B with
  | zero =>
    rw [pow_zero] at e
    have h₁ := top_depth_lt hp hX A (n:=0) (by norm_num; linarith [cod_nonneg (p:=p) B])
    have h₂ := top_depth_lt hp hY B (n:=0) (by norm_num; linarith [cod_nonneg (p:=p) A])
    refine ⟨0,Nat.zero_le _,?_⟩
    simp only [h₁,h₂,dropP,cod_top,show depth p 1 (⊤ : Submodule ℤ X) = ⊤ by ext; simp,
      show depth p 1 (⊤ : Submodule ℤ Y) = ⊤ by ext; simp, sub_self,add_zero,mul_zero,le_refl]
  | succ h ih =>
    by_cases ht : cod p (depth p k A) + cod p (depth p k B) < 2^h
    · obtain ⟨q,hq,hc⟩ := ih _ _ ht
      exact ⟨k+q,by rw [Nat.mul_succ];omega,by simpa only [depth_add] using hc⟩
    rw [pow_succ] at e
    exact ⟨k,by rw [Nat.mul_succ];omega,by
      linarith [(scales (p:=p) A k).1,(scales (p:=p) B k).1]⟩

end
end SlidingPencil
