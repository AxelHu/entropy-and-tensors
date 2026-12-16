import DiagonalDimension.FixedPoint
import DiagonalDimension.Distributed
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Eight invertible triangular contractions with an invariant parabolic foliation. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

abbrev Digit := Bool × Bool × Bool
abbrev Plane := ℝ × ℝ

def bit (i : Bool) : ℝ := if i then 1 else 0

def u (d : Digit) := (bit d.1 + Real.sqrt 2 * bit d.2.1) / 10

def v (d : Digit) := bit d.2.2 / 10

def branch (d : Digit) (p : Plane) : Plane :=
  (p.1 / 2 + u d, p.2 / 4 + u d * p.1 + (u d)^2 + v d)

def lin (d : Digit) (p : Plane) : Plane :=
  (p.1 / 2, p.2 / 4 + u d * p.1)

def straight (p : Plane) : Plane := (p.1, p.2 - p.1^2)

def bend (p : Plane) : Plane := (p.1, p.2 + p.1^2)

lemma bit_bounds (i : Bool) : 0 ≤ bit i ∧ bit i ≤ 1 := by
  cases i <;> norm_num [bit]

lemma root_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    Real.sqrt_nonneg (2:ℝ)]

lemma u_bounds (d : Digit) : 0 ≤ u d ∧ u d ≤ 3/10 := by
  have h := bit_bounds d.1
  have k := bit_bounds d.2.1
  have ht := root_bounds
  dsimp [u]
  constructor
  · exact div_nonneg (add_nonneg h.1 (mul_nonneg (Real.sqrt_nonneg _) k.1)) (by norm_num)
  · nlinarith

lemma v_bounds (d : Digit) : 0 ≤ v d ∧ v d ≤ 1/10 := by
  have h := bit_bounds d.2.2
  dsimp [v]
  constructor <;> linarith

@[simp] lemma straight_bend (p : Plane) : straight (bend p) = p := by
  simp [straight,bend]

@[simp] lemma bend_straight (p : Plane) : bend (straight p) = p := by
  simp [straight,bend]

lemma conjugacy (d : Digit) (p : Plane) :
    straight (branch d p) = (p.1/2 + u d, (straight p).2/4 + v d) := by
  ext <;> dsimp [branch,straight]; ring

lemma branch_bend (d : Digit) (p : Plane) :
    branch d (bend p) = bend (p.1/2 + u d, p.2/4 + v d) := by
  ext <;> dsimp [branch,bend]; ring

lemma branch_cont (d : Digit) : Continuous (branch d) :=
  ((continuous_fst.div_const 2).add continuous_const).prodMk
    ((((continuous_snd.div_const 4).add
      (continuous_const.mul continuous_fst)).add continuous_const).add continuous_const)

lemma branch_bijective (d : Digit) : Function.Bijective (branch d) := by
  let inv : Plane → Plane := fun p =>
    (2*(p.1-u d),4*(p.2-2*u d*(p.1-u d)-(u d)^2-v d))
  have h : Function.LeftInverse inv (branch d) := by
    intro p
    ext <;> dsimp [inv,branch] <;> ring
  have k : Function.RightInverse inv (branch d) := by
    intro p
    ext <;> dsimp [inv,branch] <;> ring
  exact ⟨h.injective,k.surjective⟩

lemma branch_contracts (d : Digit) (p q : Plane) :
    ((branch d p).1 - (branch d q).1)^2 + ((branch d p).2 - (branch d q).2)^2
      ≤ (1/2 : ℝ) * ((p.1-q.1)^2+(p.2-q.2)^2) := by
  suffices ∀ x y : ℝ, (x/2)^2 + (y/4 + u d * x)^2 ≤ (1/2 : ℝ) * (x^2+y^2) by
    dsimp [branch]
    convert this (p.1-q.1) (p.2-q.2) using 1
    ring
  intro x y
  have hu : u d ^ 2 ≤ (3/10:ℝ)^2 := by
    gcongr
    · exact (u_bounds d).1
    · exact (u_bounds d).2
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg x),
    sq_nonneg (y/4-u d*x),sq_nonneg x,sq_nonneg y]

lemma noncommuting : ∃ d e p, lin d (lin e p) ≠ lin e (lin d p) := by
  refine ⟨(false,false,false),(true,false,false),(1,0),?_⟩
  norm_num [lin,u,bit]

def tangent (p : Plane) : Plane := (1,2*p.1)

lemma covariant (d : Digit) (p : Plane) :
    tangent (branch d p) = (2:ℝ) • lin d (tangent p) := by
  ext <;> dsimp [branch,tangent,lin] <;> ring

end ParabolicLayers
