import PolarSigns.Cubic
import Mathlib.Algebra.Group.Hom.End

/-!
Every involutive ring on the hyperbolic envelope of its regular
module. The auxiliary labels are rank-one module probes.
-/
namespace PolarSigns

variable {R T : Type*} [Ring R] [StarRing R] [AddCommGroup T]

abbrev Env (R T : Type*) [Ring R] [AddCommGroup T] := R × (R →+ T)

def left (a : R) : R →+ R where
  toFun x := a * x
  map_zero' := mul_zero _
  map_add' := mul_add _

def rho (a : R) : Env R T →+ Env R T where
  toFun x := (a * x.1, x.2.comp (left (star a)))
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]

def hyp (x y : Env R T) : T := x.2 y.1 + y.2 x.1

theorem rho_star (a : R) (x y : Env R T) :
    hyp (rho a x) y = hyp x (rho (star a) y) := by
  simp [hyp,rho,left]

omit [StarRing R] in
theorem hyp_separates (s : ∀ r : R, (∀ c : R →+ T, c r = 0) → r = 0)
    (x : Env R T) (h : ∀ y, hyp x y = 0) : x = 0 := by
  apply Prod.ext
  · apply s
    intro c; simpa [hyp] using h (0,c)
  · ext r; simpa [hyp] using h (r,0)

theorem rho_add (a b : R) (x : Env R T) : rho (a+b) x = rho a x + rho b x := by
  ext <;> simp [rho,left,add_mul]

theorem rho_mul (a b : R) (x : Env R T) : rho (a*b) x = rho a (rho b x) := by
  ext <;> simp [rho,left,mul_assoc]

theorem rho_one (x : Env R T) : rho 1 x = x := by
  ext <;> simp [rho,left]

theorem rho_injective (R T : Type*) [Ring R] [StarRing R] [AddCommGroup T] :
    Function.Injective (rho (R:=R) (T:=T)) := by
  intro a b h
  have e := congrArg (fun f : Env R T →+ Env R T => (f (1,0)).1) h
  simpa [rho] using e

def probe (x : Env R T) : Env R T →+ Env R T where
  toFun y := rho y.1 x
  map_zero' := by ext <;> simp [rho,left]
  map_add' y z := rho_add _ _ x

theorem commutant (f : Env R T →+ Env R T) :
    (∀ x y, f (probe x y) = probe x (f y)) ↔ ∃ a : R, f = rho a := by
  constructor
  · intro h
    refine ⟨(f (1,0)).1,?_⟩
    apply AddMonoidHom.ext; intro x
    have e := h x (1,0)
    change f (rho 1 x) = _ at e
    rw [rho_one] at e
    exact e
  · rintro ⟨a,rfl⟩ x y
    exact (rho_mul a y.1 x).symm

end PolarSigns
