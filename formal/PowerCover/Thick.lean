import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A free finite abelian cover killing all elements of bounded order. -/
noncomputable section
namespace PowerCover
variable (A : Type*) [CommGroup A] [Fintype A] (e : ℕ) [NeZero e]

abbrev Box (A : Type*) (e : ℕ) := A → Multiplicative (ZMod (e * Nat.card A))

def thick : Box A e →* A := by
  haveI : NeZero (e * Nat.card A) := ⟨Nat.mul_ne_zero (NeZero.ne _) Nat.card_pos.ne'⟩
  apply MonoidHom.mk' (fun x : Box A e => ∏ a : A, a ^ (x a).toAdd.val)
  intro x y
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [← pow_add]
  change a ^ ((x a).toAdd + (y a).toAdd).val = _
  rw [ZMod.val_add]
  exact pow_eq_pow_of_modEq ((Nat.mod_modEq _ _).of_dvd (dvd_mul_left _ _))
    pow_card_eq_one'

theorem thick_onto : Function.Surjective (thick A e) := by
  classical
  haveI : NeZero (e * Nat.card A) := ⟨Nat.mul_ne_zero (NeZero.ne _) Nat.card_pos.ne'⟩
  intro a
  let x : Box A e := fun b => Multiplicative.ofAdd (if b = a then 1 else 0)
  refine ⟨x, ?_⟩
  change ∏ b : A, b ^ (x b).toAdd.val = a
  rw [Fintype.prod_eq_single a]
  · simp only [x, if_true]
    change a ^ (1 : ZMod (e*Nat.card A)).val = a
    conv_rhs => rw [← pow_one a]
    rw [← Nat.cast_one, ZMod.val_natCast]
    exact pow_eq_pow_of_modEq ((Nat.mod_modEq _ _).of_dvd (dvd_mul_left _ _))
      pow_card_eq_one'
  · intro b hb
    simp [x,hb]

theorem thick_kills (x : Box A e) (h : x ^ e = 1) : thick A e x = 1 := by
  haveI : NeZero (e * Nat.card A) := ⟨Nat.mul_ne_zero (NeZero.ne _) Nat.card_pos.ne'⟩
  apply Finset.prod_eq_one
  intro a _
  have he : e • (x a).toAdd = 0 := congrFun h a
  have hh : e * Nat.card A ∣ e * (x a).toAdd.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact he
  obtain ⟨c,hc⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos e) hh
  change a ^ (x a).toAdd.val = 1
  rw [hc,pow_mul,pow_card_eq_one',one_pow]

end PowerCover
