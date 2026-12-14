import Mathlib.Algebra.Star.Basic
import Mathlib.GroupTheory.DedekindFinite
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
Symmetric elements modulo additive traces. Addition of squared
norms is represented by the norm of a sum in this quotient.
-/
namespace FourCopies

variable {R : Type*} [Ring R] [StarRing R]

def tr (x : R) := x + star x
def Symm (x : R) := star x = x
def Match (a b : R) := ∃ t, a = b + tr t
def Reach (a b : R) := ∃ x, Match a (star x * b * x)
def Similar (a b : R) := ∃ x, star x * a * x = b

theorem sym_tr (x : R) : Symm (tr x) := by simp [Symm,tr,add_comm]

theorem tr_sandwich (t x : R) :
    tr (star x * t * x) = star x * tr t * x := by
  simp only [tr, star_mul, star_star]
  noncomm_ring

theorem Match.refl (a : R) : Match a a := ⟨0,by simp [tr]⟩

theorem Match.symm {a b : R} (h : Match a b) : Match b a := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨-t,by simp [tr]; abel⟩

theorem Match.trans {a b c : R} (h : Match a b) (g : Match b c) : Match a c := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨s+t,by simp only [tr,star_add]; abel⟩

theorem Match.sandwich {a b : R} (h : Match a b) (x : R) :
    Match (star x * a * x) (star x * b * x) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨star x * t * x,by rw [tr_sandwich]; noncomm_ring⟩

theorem Match.add {a b c d : R} (h : Match a b) (g : Match c d) :
    Match (a+c) (b+d) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨s+t,by simp only [tr,star_add]; abel⟩

theorem norm_add {a : R} (h : Symm a) (x y : R) :
    Match (star x * a * x + star y * a * y) (star (x+y) * a * (x+y)) := by
  refine ⟨-(star x * a * y),?_⟩
  unfold Symm at h
  simp only [tr,star_neg,star_add,star_mul,star_star,h]
  noncomm_ring

theorem Reach.trans {a b c : R} (h : Reach a b) (g : Reach b c) : Reach a c := by
  obtain ⟨x,s⟩ := h
  obtain ⟨y,t⟩ := g
  exact ⟨y*x,by simpa only [star_mul,mul_assoc] using s.trans (t.sandwich x)⟩

theorem Similar.trans {a b c : R} (h : Similar a b) (g : Similar b c) :
    Similar a c := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x*y, by simp only [star_mul,mul_assoc]⟩

theorem Similar.reverse [Finite R] {a b : R} (h : Similar a b) (unit : IsUnit b) :
    Similar b a := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨u,rfl⟩ := isUnit_of_mul_isUnit_right unit
  exact ⟨↑u⁻¹,by
    rw [← mul_assoc, ← mul_assoc, ← star_mul, Units.mul_inv, star_one, one_mul,
        mul_assoc, Units.mul_inv, mul_one]⟩

end FourCopies
