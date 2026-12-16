import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finiteness

/-! Parity of a function of too few evaluations on a binary dual. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

abbrev K := ZMod 2

theorem bit (x : K) : x = 0 ∨ x = 1 := (by decide : ∀ x : K, x = 0 ∨ x = 1) x

theorem twice (x : K) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem selfmul (x : K) : x * x = x := by rcases bit x with h|h <;> simp [h]

open Module
variable {W : Type*} [AddCommGroup W] [Module K W]
  [Fintype (Dual K W)]


theorem card_dual (W : Type*) [AddCommGroup W] [Module K W]
    [Fintype (Dual K W)] : Fintype.card (Dual K W) = 2^finrank K W := by
  rw [Module.card_eq_pow_finrank (K := K),Subspace.dual_finrank_eq,ZMod.card]

theorem paired (f : Dual K W → K) (z : Dual K W) (nz : z ≠ 0)
    (pres : ∀ c, f (c + z) = f c) : ∑ c, f c = 0 := by
  apply sum_involution (fun c _ => c + z)
  · intro c _
    exact (congrArg (f c + ·) (pres c)).trans (twice _)
  · intro c _ _
    exact fun h => nz (add_left_cancel (h.trans (add_zero c).symm))
  · intro c _
    exact mem_univ _
  · intro c _
    have hz : z + z = 0 := by ext x; exact twice _
    simp only [add_assoc,hz,add_zero]

theorem parity (s : Finset W) (hs : #s < finrank K W) (f : Dual K W → K)
    (pres : ∀ c d : Dual K W, (∀ x ∈ s, c x = d x) → f c = f d) :
    ∑ c, f c = 0 := by
  classical
  let g : Dual K W → (s → K) := fun c i => c i
  have h : Fintype.card (s → K) < Fintype.card (Dual K W) := by
    rw [Fintype.card_fun,Fintype.card_coe,ZMod.card,card_dual]
    exact Nat.pow_lt_pow_right (by decide) hs
  obtain ⟨x,y,ne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt g h
  refine paired f (x-y) (sub_ne_zero.mpr ne) ?_
  intro c
  apply pres
  intro w hw
  have eh : x w = y w := congrFun hxy ⟨w,hw⟩
  simp [eh]
end BinaryHyperplanes
