import MixedSubstitution.Basic

/-! The mixed substitution principle for three unequal errors. -/
namespace MixedSubstitution
open BiasCompression LayerPacking Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


variable {t w m : ℕ} {T : Tri X Y Z W} {A : Submodule ℤ X}
  {D : Submodule ℤ Y} {C : Submodule ℤ Z}

private lemma erase_errors (T : Tri X Y Z W) {x u x₀ x' : X}
    (h₀ : kills p (t-5*w) x₀) (he : p^w • x = u+x₀+p^(4*w) • x')
    (y : Y) {c : Z} (hc : kills p (t-2*w) c) :
    p^(t-5*w) • T (p^w • x) y c = p^(t-5*w) • T u y c := by
  rw [he]
  have h₁ : p^(t-5*w) • T x₀ y c = 0 := h₀.left T _ _
  have h₂ : p^(t-5*w) • T (p^(4*w) • x') y c = 0 := by
    rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, ← mul_smul, ← pow_add]
    exact (hc.more (by omega)).right T _ _
  simp only [map_add, LinearMap.add_apply, smul_add, h₁, h₂, add_zero]

lemma mixed {x : X} {y : Y} {z : Z} (ht : 5*w ≤ t)
    (h : ∀ u ∈ A, ∀ v ∈ D, ∀ c ∈ C, p^(t-5*w) • T u v c = 0)
    (hx : Good p t w A x) (hy : Good p t w D y) (hz : Deep p t w C z) :
    p^t • T x y z = 0 := by
  obtain ⟨u, hu, x₀, h₀, x', he⟩ := hx
  obtain ⟨v, hv, y₀, f₀, y', fe⟩ := hy
  obtain ⟨hk, c, hc, e⟩ := hz
  have hk' : kills p (t-2*w) c := by
    unfold kills
    rw [show t-2*w = w+(t-3*w) by omega, pow_add, mul_smul, ← e, ← mul_smul,
      ← pow_add, add_comm]
    exact hk
  calc
    p^t • T x y z = T x y (p^t • z) := by simp
    _ = T x y (p^(t-3*w) • c) := by rw [e]
    _ = p^(t-5*w) • T (p^w • x) (p^w • y) c := by
      simp only [map_nsmul, LinearMap.smul_apply, ← mul_smul, ← pow_add]
      rw [show t-5*w+(w+w) = t-3*w by omega]
    _ = p^(t-5*w) • T u (p^w • y) c := erase_errors T h₀ he _ hk'
    _ = p^(t-5*w) • T u v c := erase_errors T.flip f₀ fe u hk'
    _ = 0 := h _ hu _ hv _ hc

lemma short_box {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
    (h : BoxZero T U V L) {s : ℕ} (hs : 3*m ≤ s) :
    ∀ u ∈ depth p m U, ∀ v ∈ depth p m V, ∀ c ∈ depth p m L,
      p^s • T u v c = 0 := by
  intro u hu v hv c hc
  have h₀ : kills p (m+(m+m)) (T u v c) := by
    simpa only [kills, map_nsmul, LinearMap.smul_apply, ← mul_smul, ← pow_add] using
      h _ (mem_depth.mp hu) _ (mem_depth.mp hv) _ (mem_depth.mp hc)
  exact h₀.more (by omega)


end
end MixedSubstitution
