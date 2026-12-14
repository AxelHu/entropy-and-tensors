import WireMoments.Stationary
import Mathlib.Data.ZMod.Basic

/-! If a unit multiple of the form is quadratic in its polar
coordinates, changing a primitive character does not change
the sum modulo a square. -/
namespace WireMoments
open FourCopies

theorem square_annihilator {p : ℕ} [NeZero p] {a b : ZMod (p*p)}
    (ha : (p:ZMod (p*p))*a=0) (hb : (p:ZMod (p*p))*b=0) : a*b=0 := by
  have e : ((p*a.val:ℕ):ZMod (p*p))=0 := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ha]
  have d : p ∣ a.val := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos p)
    ((ZMod.natCast_eq_zero_iff _ _).mp e)
  obtain ⟨m,hm⟩ := d
  rw [← ZMod.natCast_zmod_val a,hm,Nat.cast_mul,mul_comm (p:ZMod (p*p)),mul_assoc,hb,mul_zero]

theorem unramified {p : ℕ} [NeZero p] {X J : Type*}
    [AddCommGroup X] [Fintype X] [Fintype J]
    (q : X → ZMod (p*p)) (h : Quad q)
    (z : ∀ x, q (p • x) = 0)
    (a : ZMod (p*p)) (unit : IsUnit a)
    (c : J → ZMod (p*p)) (u v : J → X)
    (factor : ∀ x, a * q x = ∑ j, c j * (diff q x (u j) * diff q x (v j)))
    (χ ψ : AddChar (ZMod (p*p)) ℂ)
    (full : ∀ g, χ g=1 ↔ g=0) (also : ∀ g, ψ g=1 ↔ g=0) :
    freq q χ=freq q ψ := by
  refine stationary q h (nsmulAddMonoidHom p) z ?_ χ ψ full also
  intro x hx
  have e (y : X) : (p:ZMod (p*p)) * diff q x y=0 := by
    let f : X →+ ZMod (p*p) := AddMonoidHom.mk' (diff q x) (h x)
    rw [← nsmul_eq_mul]
    exact (map_nsmul f p y).symm.trans (hx y)
  apply unit.mul_right_eq_zero.mp
  rw [factor]
  exact Finset.sum_eq_zero fun i _ => by
    rw [square_annihilator (e _) (e _),mul_zero]

end WireMoments
