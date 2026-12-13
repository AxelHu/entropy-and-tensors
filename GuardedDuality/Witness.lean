import GuardedDuality.Functionals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorial.Basic

/-! # An exact quasi-uniform test profile

Each of eight binary rows is repeated 32 times its indicated weight.
For a projection S the fibers list gives its nonzero multiplicities
before the common factor 32. All projected words of this type have
equal probability. Both logarithmic signs reduce to strict inequalities
between explicit integers.
-/
namespace GuardedDuality
namespace Witness
open Point

abbrev Row := Finset Point × ℕ

def rows : List Row := [(∅,1), ({c,d},3), ({b,e},3), ({b,c},1),
  ({a},1), ({a,c},1), ({a,b},1), ({a,b,c},1)]

def split (i : Point) (L : List Row) : List (List Row) :=
  [L.filter (fun r => i ∈ r.1), L.filter (fun r => i ∉ r.1)]

def fibers (S : Finset Point) : List ℕ :=
  let blocks := [a,b,c,d,e].foldl
    (fun X i => if i ∈ S then X.flatMap (split i) else X) [rows]
  (blocks.filter (fun L => L ≠ [])).map (fun L => (L.map Prod.snd).sum)

noncomputable section

def test (g : ℕ → ℝ) : Profile := fun S => g 12 - ((fibers S).map g).sum

lemma test_empty (g : ℕ → ℝ) : test g ∅ = 0 := by
  unfold test
  rw [show fibers ∅ = [12] by decide +kernel]
  simp

def F (j : ℕ) : ℕ := (32 * j).factorial

def h (q : ℝ) : Profile := test (fun i => Real.logb q (F i))

set_option maxRecDepth 10000 in
lemma back_integer :
    128 * F 1 ^ 12 * F 6 ^ 3 * F 5 ^ 2 < F 2 * F 4 ^ 5 * F 3 ^ 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
lemma ing_integer :
    128 * F 2 ^ 2 * F 4 ^ 2 * F 9 ^ 2 < F 6 ^ 5 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma backward_formula (g : ℕ → ℝ) :
    backward (test g) = 12*g 1 + 3*g 6 + 2*g 5 - g 2 - 5*g 4 - 6*g 3 := by
  unfold backward test
  rw [show fibers {a,d,e} = [4,3,3,2] by decide +kernel,
      show fibers {b,d,e} = [3,3,3,3] by decide +kernel,
      show fibers {c,d,e} = [3,3,3,3] by decide +kernel,
      show fibers {a,c,e} = [2,2,4,3,1] by decide +kernel,
      show fibers {a,b,e} = [2,2,3,1,4] by decide +kernel,
      show fibers {a,c,d} = [2,2,3,1,4] by decide +kernel,
      show fibers {a,b,d} = [2,2,4,3,1] by decide +kernel,
      show fibers {b,c,d,e} = [2,3,1,3,1,2] by decide +kernel,
      show fibers {a,e} = [4,3,5] by decide +kernel,
      show fibers {a,d} = [4,3,5] by decide +kernel,
      show fibers {a,b,c} = [1,1,1,1,1,3,3,1] by decide +kernel,
      show fibers {a,b,d,e} = [2,2,3,1,3,1] by decide +kernel,
      show fibers {a,c,d,e} = [2,2,3,1,3,1] by decide +kernel,
      show fibers {d,e} = [3,3,6] by decide +kernel]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

set_option maxHeartbeats 2000000 in
lemma ingleton_formula (g : ℕ → ℝ) :
    ingleton (test g) = 2*g 2 + 2*g 4 + 2*g 9 - 5*g 6 := by
  unfold ingleton test
  rw [show fibers {b,d} = [6,3,3] by decide +kernel,
      show fibers {b,e} = [3,3,6] by decide +kernel,
      show fibers {b,d,e} = [3,3,3,3] by decide +kernel,
      show fibers {c,d} = [3,3,6] by decide +kernel,
      show fibers {c,e} = [6,3,3] by decide +kernel,
      show fibers {c,d,e} = [3,3,3,3] by decide +kernel,
      show fibers {b,c} = [2,4,4,2] by decide +kernel,
      show fibers {d} = [3,9] by decide +kernel,
      show fibers {e} = [3,9] by decide +kernel,
      show fibers {d,e} = [3,3,6] by decide +kernel]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

lemma positive (j : ℕ) : 0 < (F j : ℝ) := by
  exact_mod_cast Nat.factorial_pos (32 * j)

variable {q : ℝ} (hq : 1 < q) (hQ : q ≤ 128)
include hq hQ

theorem back_gap : backward (h q) < -1 := by
  have x : (128 : ℝ) * F 1 ^ 12 * F 6 ^ 3 * F 5 ^ 2 < F 2 * F 4 ^ 5 * F 3 ^ 6 := by
    exact_mod_cast back_integer
  have y := Real.logb_lt_logb hq
    (mul_pos (mul_pos (mul_pos (show (0:ℝ) < 128 by norm_num)
      (pow_pos (positive 1) _)) (pow_pos (positive 6) _)) (pow_pos (positive 5) _)) x
  have z := Real.logb_le_logb_of_le hq (show 0 < q by linarith) hQ
  rw [Real.logb_self_eq_one hq] at z
  have j (i : ℕ) : (F i : ℝ) ≠ 0 := (positive i).ne'
  rw [Real.logb_mul (mul_ne_zero (mul_ne_zero (show (128:ℝ) ≠ 0 by norm_num) (pow_ne_zero 12 (j 1))) (pow_ne_zero 3 (j 6))) (pow_ne_zero 2 (j 5)),
      Real.logb_mul (mul_ne_zero (show (128:ℝ) ≠ 0 by norm_num) (pow_ne_zero 12 (j 1))) (pow_ne_zero 3 (j 6)),
      Real.logb_mul (show (128:ℝ) ≠ 0 by norm_num) (pow_ne_zero 12 (j 1)),
      Real.logb_mul (mul_ne_zero (j 2) (pow_ne_zero 5 (j 4))) (pow_ne_zero 6 (j 3)),
      Real.logb_mul (j 2) (pow_ne_zero 5 (j 4))] at y
  simp only [Real.logb_pow] at y
  unfold h
  rw [backward_formula]
  push_cast at y
  linarith only [z,y]

theorem ing_gap : ingleton (h q) < -1 := by
  have x : (128 : ℝ) * F 2 ^ 2 * F 4 ^ 2 * F 9 ^ 2 < F 6 ^ 5 := by
    exact_mod_cast ing_integer
  have y := Real.logb_lt_logb hq
    (mul_pos (mul_pos (mul_pos (show (0:ℝ) < 128 by norm_num)
      (pow_pos (positive 2) _)) (pow_pos (positive 4) _)) (pow_pos (positive 9) _)) x
  have z := Real.logb_le_logb_of_le hq (show 0 < q by linarith) hQ
  rw [Real.logb_self_eq_one hq] at z
  have j (i : ℕ) : (F i : ℝ) ≠ 0 := (positive i).ne'
  rw [Real.logb_mul (mul_ne_zero (mul_ne_zero (show (128:ℝ) ≠ 0 by norm_num) (pow_ne_zero 2 (j 2))) (pow_ne_zero 2 (j 4))) (pow_ne_zero 2 (j 9)),
      Real.logb_mul (mul_ne_zero (show (128:ℝ) ≠ 0 by norm_num) (pow_ne_zero 2 (j 2))) (pow_ne_zero 2 (j 4)),
      Real.logb_mul (show (128:ℝ) ≠ 0 by norm_num) (pow_ne_zero 2 (j 2))] at y
  simp only [Real.logb_pow] at y
  unfold h
  rw [ingleton_formula]
  push_cast at y
  linarith only [z,y]

end
end Witness
end GuardedDuality
