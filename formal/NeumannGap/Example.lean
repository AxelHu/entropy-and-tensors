import DigitTPP.Sets
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-! Equality in the old packing bound, and the strict counterexample at 20. -/
namespace NeumannGap.Affine
open DigitTPP

@[ext] structure Aff (K : Type*) [Field K] where
  a : Kˣ
  b : K

variable {K : Type*} [Field K]

instance : Group (Aff K) where
  mul x y := ⟨x.a*y.a,x.b+x.a.val*y.b⟩
  one := ⟨1,0⟩
  inv x := ⟨x.a⁻¹, -x.a.inv*x.b⟩
  mul_assoc x y z := by
    apply Aff.ext
    · exact mul_assoc _ _ _
    · change x.b + x.a.val*y.b + (x.a*y.a).val*z.b =
        x.b + x.a.val*(y.b + y.a.val*z.b)
      rw [Units.val_mul]
      ring
  one_mul x := by
    apply Aff.ext
    · exact one_mul _
    · change 0+(1:Kˣ).val*x.b = x.b
      simp
  mul_one x := by
    apply Aff.ext
    · exact mul_one _
    · change x.b+x.a.val*0=x.b
      simp
  inv_mul_cancel x := by
    apply Aff.ext
    · exact inv_mul_cancel _
    · change -x.a.inv*x.b+(x.a⁻¹).val*x.b=0
      rw [Units.val_inv_eq_inv_val]
      simp

def X (a : Kˣ) : Aff K := ⟨a,0⟩
def Y (a : Kˣ) : Aff K := ⟨a,1-a.val⟩
def Z (k : Bool) : Aff K := if k then ⟨-1,1⟩ else 1

def atOne (x : Aff K) := x.b+x.a.val

lemma eval (i i' j j' : Kˣ) :
    atOne (X i * (X i')⁻¹ * (Y j * (Y j')⁻¹)) = (i*i'⁻¹).val := by
  change (0 + i.val * (-i'.inv*0)) + (i*i'⁻¹).val *
    ((1-j.val) + j.val * (-j'.inv*(1-j'.val))) + ((i*i'⁻¹)*(j*j'⁻¹)).val = _
  rw [Units.val_mul (i*i'⁻¹) (j*j'⁻¹), Units.val_mul j j'⁻¹]
  change _ + (i*i'⁻¹).val*(j.val*j'.inv) = _
  linear_combination (i*i'⁻¹).val*j.val * j'.inv_val

lemma triple : UniqueTriple (X (K:=K)) Y Z := by
  intro i i' j j' k k' e
  have s := eq_inv_of_mul_eq_one_left e
  rw [mul_inv_rev,inv_inv] at s
  have t := eval i i' j j'
  rw [s] at t
  have ek : k = k' := by
    by_contra ne
    have h0 : (i*i'⁻¹).val = 0 := by
      rw [← t]
      cases k <;> cases k' <;> try contradiction
      · rw [show (Z false:Aff K) = 1 by rfl,inv_one,mul_one]
        change 1 + ((-1:Kˣ).val) = 0
        simp
      · rw [show (Z false:Aff K) = 1 by rfl,one_mul]
        change -(-1:Kˣ).inv*1 + ((-1:Kˣ)⁻¹).val = 0
        simp
    exact (i*i'⁻¹).ne_zero h0
  subst k'
  rw [mul_inv_cancel] at s t
  have ei : i = i' := by
    apply mul_inv_eq_one.mp
    apply Units.ext
    rw [← t]
    change (0:K)+(1:Kˣ).val = (1:Kˣ).val
    simp
  subst i'
  rw [mul_inv_cancel,one_mul] at s
  exact ⟨rfl,congrArg Aff.a (mul_inv_eq_one.mp s),rfl⟩

def coding (K : Type*) [Field K] : Kˣ × K ≃ Aff K :=
  ⟨fun w => ⟨w.1,w.2⟩, fun h => (h.a,h.b),fun _ => rfl,fun _ => rfl⟩

instance [Fintype K] [DecidableEq K] : Fintype (Aff K) :=
  Fintype.ofEquiv (Kˣ × K) (coding K)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma counterexample :
    Fintype.card (Aff (ZMod 5)) = 20 ∧
    UniqueTriple (X (K:=ZMod 5)) Y Z ∧
    8 * (Fintype.card (ZMod 5)ˣ * Fintype.card (ZMod 5)ˣ * Fintype.card Bool)^2 >
      Fintype.card (Aff (ZMod 5)) ^ 3 := by
  have e : Fintype.card (Aff (ZMod 5)) = 20 := by
    rw [← Fintype.card_congr (coding (ZMod 5)), Fintype.card_prod, Fintype.card_units, ZMod.card]
  exact ⟨e,triple,by rw [e,Fintype.card_units,ZMod.card,Fintype.card_bool]; decide⟩

end NeumannGap.Affine
