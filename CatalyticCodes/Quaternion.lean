import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Prod

/-!
A natural anti-isometry of four copies, valid over every exponent,
including even exponents. All phases are written additively.
-/

namespace CatalyticCodes

abbrev Four (A : Type*) := A × A × A × A
variable {A R : Type*} [AddCommGroup A] [AddCommGroup R]

structure Coeff where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Coeff

def norm (s : Coeff) := s.a ^ 2 + s.b ^ 2 + s.c ^ 2 + s.d ^ 2

theorem exist_norm (m : ℕ) (hm : 0 < m) : ∃ s : Coeff, s.norm + 1 = (m : ℤ) := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (m - 1)
  refine ⟨⟨a,b,c,d⟩, ?_⟩
  have e : ((a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (d : ℤ)^2) + 1 = m := by
    exact_mod_cast show a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1 = m by omega
  exact e

def inv (s : Coeff) : Coeff := ⟨-s.a, s.b, s.c, s.d⟩
@[simp] theorem inv_inv (s : Coeff) : s.inv.inv = s := by simp [inv]
@[simp] theorem norm_inv (s : Coeff) : s.inv.norm = s.norm := by simp [inv,norm]

def rot (s : Coeff) (x : Four A) : Four A :=
  let (u,v,w,z) := x
  (s.a • u - s.b • v - s.c • w - s.d • z,
   s.b • u + s.a • v - s.d • w + s.c • z,
   s.c • u + s.d • v + s.a • w - s.b • z,
   s.d • u - s.c • v + s.b • w + s.a • z)

theorem rot_add (s : Coeff) (x y : Four A) : s.rot (x + y) = s.rot x + s.rot y := by
  ext <;> simp [rot,smul_add] <;> abel

theorem rot_natural {B : Type*} [AddCommGroup B] (f : A →+ B) (s : Coeff) (x : Four A) :
    (f (s.rot x).1, f (s.rot x).2.1, f (s.rot x).2.2.1, f (s.rot x).2.2.2) =
    s.rot (f x.1, f x.2.1, f x.2.2.1, f x.2.2.2) := by simp [rot]

set_option maxHeartbeats 850000 in
theorem rot_inv (s : Coeff) (x : Four A) : s.inv.rot (s.rot x) = (-s.norm) • x := by
  ext <;> simp only [inv,rot,norm,Prod.smul_fst,Prod.smul_snd] <;> module

def Good (s : Coeff) (A : Type*) [AddCommGroup A] := ∀ x : A, s.norm • x = -x

theorem good_of_ann {m : ℕ} (s : Coeff) (e : s.norm + 1 = (m : ℤ))
    (h : ∀ x : A, m • x = 0) : s.Good A := by
  intro x
  rw [← add_eq_zero_iff_eq_neg]
  simpa [← e,add_smul] using (show (m : ℤ) • x = 0 by simp [h x])

theorem good_left (s : Coeff) (hs : s.Good A) (x : Four A) :
    s.inv.rot (s.rot x) = x := by
  rw [rot_inv]
  ext <;> simp [hs _]

def perm (s : Coeff) (hs : s.Good A) : Four A ≃ Four A where
  toFun := s.rot
  invFun := s.inv.rot
  left_inv := s.good_left hs
  right_inv := by
    intro x
    have h : s.inv.Good A := by intro z; rw [norm_inv]; exact hs z
    simpa using s.inv.good_left h x

end Coeff

variable {D : Type*} [AddCommGroup D]
def pair4 (B : A →+ D →+ R) (x : Four A) (y : Four D) : R :=
  B x.1 y.1 + B x.2.1 y.2.1 + B x.2.2.1 y.2.2.1 + B x.2.2.2 y.2.2.2

theorem adjoint (s : Coeff) (B : A →+ D →+ R) (x : Four A) (y : Four D) :
    pair4 B (s.rot x) y = -pair4 B x (s.inv.rot y) := by
  simp only [pair4,Coeff.rot,Coeff.inv,map_add,map_sub,map_zsmul,
    AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddMonoidHom.zsmul_apply,neg_smul,map_neg]
  abel

theorem anti (s : Coeff) (hs : s.Good D) (B : A →+ D →+ R) (x : Four A) (y : Four D) :
    pair4 B (s.rot x) (s.rot y) = -pair4 B x y := by
  rw [adjoint, s.good_left hs]

end CatalyticCodes
