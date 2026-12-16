import BinaryHyperplanes.Hyperplane
import Mathlib.Tactic.Ring

/-! The cutoff four is necessary: multiplication modulo t³+t+1. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module
abbrev Cube := K × K × K

def prod3 (x y : Cube) : Cube :=
  (x.1*y.1+x.2.1*y.2.2+x.2.2*y.2.1,
   x.1*y.2.1+x.2.1*y.1+x.2.1*y.2.2+x.2.2*y.2.1+x.2.2*y.2.2,
   x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1+x.2.2*y.2.2)

def cubic : Cube →ₗ[K] Cube →ₗ[K] Cube where
  toFun x :=
    { toFun := prod3 x
      map_add' := by intro y z; ext <;> simp [prod3] <;> ring
      map_smul' := by intro a y; ext <;> simp [prod3] <;> ring }
  map_add' := by intro x y; ext <;> simp [prod3] <;> ring
  map_smul' := by intro a y; ext <;> simp [prod3] <;> ring

theorem example_three :
    ∃ (B : Cube →ₗ[K] Cube →ₗ[K] Cube) (U : Submodule K Cube) (e : Cube),
    finrank K Cube = 3 ∧ finrank K U = 2 ∧ e ≠ 0 ∧
    (∀ x y, B x y = B y x) ∧ (∀ x y, B x y = 0 → x = 0 ∨ y = 0) ∧
    ∀ x ∈ U, ∀ y ∈ U, B x y ≠ e := by
  let p : Dual K Cube := (LinearMap.snd K K K).comp (LinearMap.snd K K (K × K))
  have pn : p ≠ 0 := fun e => (one_ne_zero : (1:K) ≠ 0) (LinearMap.congr_fun e (0,0,1))
  have d : finrank K Cube = 3 := by simp [Cube,Module.finrank_prod]
  refine ⟨cubic,LinearMap.ker p,(1,1,1),d,?_,by decide,?_,?_,?_⟩
  · have g := dimker _ pn
    omega
  · change ∀ x y : Cube, prod3 x y = prod3 y x
    decide
  · change ∀ x y : Cube, prod3 x y = 0 → x = 0 ∨ y = 0
    decide
  · change ∀ x : Cube, x.2.2 = 0 → ∀ y : Cube, y.2.2 = 0 → prod3 x y ≠ (1,1,1)
    decide
end BinaryHyperplanes
