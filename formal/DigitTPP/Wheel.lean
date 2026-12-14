import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Cyclic rotation by a block in a finite residue ring. -/
noncomputable section
namespace DigitTPP

abbrev Cyc (r : ℕ) := Multiplicative (ZMod r)
abbrev width (B r : ℕ) := B^r-1
abbrev R (B r : ℕ) := ZMod (width B r)

variable {B r : ℕ} [NeZero r]

omit [NeZero r] in
lemma width_cast (h : 1 < B) : (width B r : ℤ) = (B : ℤ)^r-1 := by
  rw [width,Nat.cast_sub (Nat.one_le_pow r B (by omega)),Nat.cast_pow,Nat.cast_one]

lemma width_pos (h : 1 < B) : 0 < width B r :=
  Nat.sub_pos_of_lt (one_lt_pow₀ h (NeZero.ne r))

omit [NeZero r] in
lemma turn (h : 1 < B) : (B : R B r)^r = 1 := by
  rw [← Nat.cast_pow]
  calc
    _ = ((width B r + 1 : ℕ) : R B r) :=
      congrArg Nat.cast (Nat.sub_add_cancel (Nat.one_le_pow r B (by omega))).symm
    _ = 1 := by rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add]

def scale (r : ℕ) [NeZero r] (h : 1 < B) : Cyc r →* R B r where
  toFun t := (B : R B r)^t.toAdd.val
  map_one' := by simp
  map_mul' := by
    intro t u
    change (B : R B r)^(t.toAdd+u.toAdd).val = _
    rw [ZMod.val_add, ← pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (turn h)

def action {m r : ℕ} (f : Cyc r →* ZMod m) :
    Cyc r →* MulAut (Cyc m) := by
  let applyElem (t : Cyc r) (x : Cyc m) :=
    Multiplicative.ofAdd (f t * x.toAdd)
  have comp (a b : Cyc r) (x : Cyc m) : applyElem (a*b) x = applyElem a (applyElem b x) := by
    simp [applyElem,map_mul,mul_assoc]
  have unit (x : Cyc m) : applyElem 1 x = x := by simp [applyElem]
  apply MonoidHom.mk' (fun a => (⟨⟨applyElem a, applyElem a⁻¹, fun x => by rw [← comp,inv_mul_cancel,unit],
    fun x => by rw [← comp,mul_inv_cancel,unit]⟩, fun x y => by
    simp [applyElem,mul_add]⟩ : MulAut _))
  intro a b
  exact MulEquiv.ext (comp a b)

abbrev rotate (r : ℕ) [NeZero r] (h : 1 < B) := action (scale r h)

abbrev Wheel (r : ℕ) [NeZero r] (h : 1 < B) := Cyc (width B r) ⋊[rotate r h] Cyc r

end DigitTPP
