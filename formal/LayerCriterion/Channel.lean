import BiasCompression.Trilinear

/-! Three additive channels, one on each axis, and the layer test. -/
namespace LayerCriterion
open Submodule BiasCompression
noncomputable section
universe u v w
variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {W : Type w} [AddCommGroup W]
  {A B C : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (T : X →ₗ[ℤ] Y →ₗ[ℤ] Z →ₗ[ℤ] W)
  (f : X →ₗ[ℤ] A) (g : Y →ₗ[ℤ] B) (h : Z →ₗ[ℤ] C)

def Factors : Prop :=
  ∃ (a : A →ₗ[ℤ] Y →ₗ[ℤ] Z →ₗ[ℤ] W) (b : B →ₗ[ℤ] Z →ₗ[ℤ] X →ₗ[ℤ] W)
    (c : C →ₗ[ℤ] X →ₗ[ℤ] Y →ₗ[ℤ] W),
    ∀ x y z, T x y z = a (f x) y z + b (g y) z x + c (h z) x y

def Layers : Prop :=
  ∀ (n : ℕ) (x : X) (y : Y) (z : Z),
    n • f x = 0 → n • g y = 0 → n • h z = 0 → n • T x y z = 0

variable {T f g h}

lemma Factors.layers (H : Factors T f g h) : Layers T f g h := by
  obtain ⟨a,b,c,e⟩ := H
  intro n x y z hx hy hz
  rw [e,nsmul_add,nsmul_add]
  have u := congrArg (fun t => a t y z) hx
  have v := congrArg (fun t => b t z x) hy
  have w := congrArg (fun t => c t x y) hz
  simp only [map_zero, map_nsmul, LinearMap.smul_apply, LinearMap.zero_apply] at u v w
  rw [u,v,w,zero_add,zero_add]

lemma Layers.rot (H : Layers T f g h) : Layers (rotate T) h f g :=
  fun n z x y hz hx hy => H n x y z hx hy hz

lemma Factors.back (H : Factors (rotate T) h f g) : Factors T f g h := by
  obtain ⟨c,a,b,e⟩ := H
  refine ⟨a,b,c,fun x y z => ?_⟩
  have t := e z x y
  change T x y z = _ at t
  rw [t]
  abel


end
end LayerCriterion
