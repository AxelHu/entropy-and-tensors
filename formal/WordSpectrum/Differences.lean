import WordSpectrum.Nest
import WordSpectrum.Bands
import Mathlib.Tactic.NoncommRing

/-! The first difference of a commutator is the associative bracket times a unit. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {k a b : ℕ} {R G : Type} [Ring R] [Group G]

def finiteSub [Finite G] (P : G → Prop) (ho : P 1)
    (hm : ∀ x y, P x → P y → P (x*y)) : Subgroup G where
  carrier := {x | P x}
  one_mem' := ho
  mul_mem' := hm _ _
  inv_mem' := by
    intro x hx
    have hp (n : ℕ) : P (x^n) := by
      induction n with
      | zero => rw [pow_zero];exact ho
      | succ n ih => rw [pow_succ];exact hm _ _ ih hx
    have he : x^(Nat.card G - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ,Nat.sub_add_cancel Nat.card_pos,pow_card_eq_one']
    exact he ▸ hp _

def delta (u : (Square k R)ˣ) := (u : Square k R) - 1

variable {u v : (Square k R)ˣ}

@[simp] lemma delta_one : delta (1 : (Square k R)ˣ) = 0 := sub_self _

lemma delta_mul (u v : (Square k R)ˣ) :
    delta (u*v) = delta u + delta v + delta u * delta v := by
  simp only [delta,Units.val_mul]
  noncomm_ring

lemma delta_comm (u v : (Square k R)ˣ) :
    delta ⁅u,v⁆ = (delta u * delta v - delta v * delta u) * ↑(u⁻¹*v⁻¹) := by
  have e : delta u * delta v - delta v * delta u =
      (u : Square k R) * v - (v : Square k R) * u := by
    unfold delta;noncomm_ring
  rw [e,commutatorElement_def,delta,Units.val_mul,Units.val_mul,Units.val_mul,Units.val_mul,
    sub_mul,mul_assoc (v : Square k R),←mul_assoc (u : Square k R) _ _,
    Units.mul_inv,one_mul,Units.mul_inv,mul_assoc]

lemma delta_band (hu : Band a (delta u)) (hv : Band a (delta v)) :
    Band a (delta (u*v)) := by
  rw [delta_mul]
  exact (hu.add hv).add ((hu.mul hv).down (by omega))

lemma comm_band (hu : Band a (delta u)) (hv : Band b (delta v)) :
    Band (a+b) (delta u * delta v - delta v * delta u) :=
  (hu.mul hv).sub ((hv.mul hu).down (by omega))

lemma delta_comm_error (hu : Band a (delta u)) (hv : Band b (delta v))
    (hi : Band 1 (delta (u⁻¹*v⁻¹))) :
    Band (a+b+1) (delta ⁅u,v⁆ - (delta u * delta v - delta v * delta u)) := by
  have h := (comm_band hu hv).mul hi
  rw [delta_comm]
  simpa only [delta,mul_sub,mul_one] using h

end WordSpectrum
