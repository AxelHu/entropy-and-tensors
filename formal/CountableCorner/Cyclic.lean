import LayerCriterion.Diagonal
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Cyclic coordinates and linear evaluation of compatible data. -/
namespace CountableCorner
open Submodule Finset LayerCriterion
noncomputable section
variable {R X A W : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
    {f : X →ₗ[R] A}

def Coherent (f : X →ₗ[R] A) (u : ℕ → X) : Prop :=
  (∀ x, ∃ c, f (Finsupp.linearCombination R u c) = f x) ∧
  (∀ c, f (Finsupp.linearCombination R u c) = 0 → ∀ j, c j • f (u j) = 0)

structure Atlas (f : X →ₗ[R] A) where
  u : ℕ → X
  axes : Coherent f u
  t : ℕ → ℕ → R
  cross : ∀ j l r, r • f (u l) = 0 → (r * t j l) • f (u j) = 0
  residual : ∀ j l r, r • f (u j) = 0 → (r * (1 - t j l)) • f (u l) = 0

namespace Atlas
variable (b : Atlas f)

def c (x : X) := (b.axes.1 x).choose

lemma synth (x : X) : f (Finsupp.linearCombination R b.u (b.c x)) = f x :=
  (b.axes.1 x).choose_spec

lemma coords {x : X} {r : R} (h : r • f x = 0) (j : ℕ) :
    (r * b.c x j) • f (b.u j) = 0 := by
  have k := b.axes.2 (r • b.c x) (by rw [map_smul,map_smul,synth,h]) j
  rw [Finsupp.smul_apply,smul_eq_mul] at k
  exact k

lemma annihilate (v : ℕ → W) (hv : ∀ j (r : R), r • f (b.u j) = 0 → r • v j = 0)
    {a : ℕ →₀ R} (ha : f (Finsupp.linearCombination R b.u a) = 0) :
    Finsupp.linearCombination R v a = 0 := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  exact Finset.sum_eq_zero fun j _ => hv j _ (b.axes.2 a ha j)

def extend (v : ℕ → W) (hv : ∀ j (r : R), r • f (b.u j) = 0 → r • v j = 0) : X →ₗ[R] W where
  toFun x := Finsupp.linearCombination R v (b.c x)
  map_add' x y := by
    rw [←map_add,←sub_eq_zero,←map_sub]
    apply b.annihilate v hv
    simp only [map_sub,map_add,synth,sub_self]
  map_smul' r x := by
    change _ = r • _
    rw [←map_smul,←sub_eq_zero,←map_sub]
    apply b.annihilate v hv
    simp only [map_sub,map_smul,synth,sub_self]

lemma killed (v : ℕ → W) (hv : ∀ j (r : R), r • f (b.u j) = 0 → r • v j = 0)
    {x : X} (hx : f x = 0) : b.extend v hv x = 0 :=
  b.annihilate v hv (by rw [b.synth,hx])

end Atlas
end
end CountableCorner
