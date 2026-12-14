import MixedSubstitution.Transfer

/-! Interaction of the weak cuts with the simultaneous short-slot pencils. -/
namespace MixedSubstitution
open BiasCompression LayerPacking Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable {t w v : ℕ} {T : Tri X Y Z W} {A : Submodule ℤ X}
  {D : Submodule ℤ Y} {C : Submodule ℤ Z} {x xs xg : X} {y : Y} {z : Z}

def Near (p t v : ℕ) (A : Submodule ℤ X) (x : X) : Prop :=
  ∃ a ∈ A, ∃ b : X, p^t • (x-a) = p^(t+v) • b

def Pieces (p t v w : ℕ) (A : Submodule ℤ X) (x : X) : Prop :=
  Near p t v A x ∧ ∃ xs xg : X, p^t • x = p^t • (xs+xg) ∧ kills p (t+v) xs ∧
    (∃ a ∈ A, ∃ b : X, xs = a+p^v • b) ∧ Good p t w A xg

private lemma near_remaining (h : Near p t v A x) (he : p^t • x = p^t • (xs+xg))
    (h' : ∃ a ∈ A, ∃ b : X, xs = a+p^v • b) : Near p t v A xg := by
  obtain ⟨a, ha, b, e⟩ := h
  obtain ⟨a', ha', b', f⟩ := h'
  refine ⟨a-a', A.sub_mem ha ha', b-b', ?_⟩
  rw [smul_sub, he, f, smul_add, smul_add, ← mul_smul, ← pow_add] at e
  rw [smul_sub, smul_sub, smul_sub]
  rw [← e]
  abel

private lemma small_against_near (hk : kills p (t+v) x) (h : Near p t v D y)
    (h₀ : ∀ b ∈ D, p^t • T x b z = 0) : p^t • T x y z = 0 := by
  obtain ⟨a, ha, b, e⟩ := h
  have he := congrArg (fun u => T x u z) e
  simpa only [map_nsmul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, smul_sub,
    h₀ _ ha, sub_zero, hk.left T b z] using he

private lemma pieces_eval (T : Tri X Y Z W) (he : p^t • x = p^t • (xs+xg)) (y : Y) (z : Z) :
    p^t • T x y z = p^t • T xs y z + p^t • T xg y z := by
  simpa only [map_nsmul, LinearMap.smul_apply, map_add, LinearMap.add_apply, smul_add]
    using congrArg (fun u => T u y z) he

lemma combine (ht : 5*w ≤ t)
    (h : ∀ a ∈ A, ∀ d ∈ D, ∀ c ∈ C, p^(t-5*w) • T a d c = 0)
    (hx : Pieces p t v w A x) (hy : Pieces p t v w D y) (hz : Deep p t w C z)
    (ha : ∀ a ∈ A, p^t • T a y z = 0) (hd : ∀ d ∈ D, p^t • T x d z = 0) :
    p^t • T x y z = 0 := by
  obtain ⟨hn, xs, xg, ex, kx, hxs, hxg⟩ := hx
  obtain ⟨hn', ys, yg, ey, ky, _, hyg⟩ := hy
  have h₁ : ∀ d ∈ D, p^t • T xs d z = 0 := by
    intro d hD
    have hh := hd d hD
    rw [pieces_eval T ex, mixed ht h hxg (good_of_mem hD) hz, add_zero] at hh
    exact hh
  have h₂ : ∀ a ∈ A, p^t • T a ys z = 0 := by
    intro a hA
    have hh := ha a hA
    change p^t • T.flip y a z = 0 at hh
    rw [pieces_eval T.flip ey] at hh
    simpa only [LinearMap.flip_apply, mixed ht h (good_of_mem hA) hyg hz, add_zero] using hh
  have h₃ : p^t • T xg ys z = 0 :=
    small_against_near (T:=T.flip) ky (near_remaining hn ex hxs) h₂
  rw [pieces_eval T ex, small_against_near kx hn' h₁, zero_add]
  change p^t • T.flip y xg z = 0
  rw [pieces_eval T.flip ey]
  simp only [LinearMap.flip_apply, h₃, mixed ht h hxg hyg hz, add_zero]


end
end MixedSubstitution
