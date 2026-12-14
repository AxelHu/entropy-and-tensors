import QuadraticTPP.Layer
import Mathlib.Data.Complex.Basic

/-! The radical of the central-character commutator form. -/
noncomputable section
namespace QuadraticTPP.Layer
open Subgroup ClassThree QuotientGroup
open scoped commutatorElement

variable {G : Type*} [Group G] (s : Layer G)

def twisted (χ : s.W →* ℂ) : Subgroup G where
  carrier := {x | ∀ a, χ (s.c x a) = 1}
  one_mem' := by
    intro a
    have e : s.c 1 a = 1 := Subtype.ext (by simp [c,commutatorElement_def])
    rw [e, map_one]
  mul_mem' := by
    intro x y hx hy a
    rw [s.cLeft, map_mul, hx, hy, one_mul]
  inv_mem' := by
    intro x hx a
    have e : s.c (x*x⁻¹) a = 1 := Subtype.ext (by simp [c,commutatorElement_def])
    rw [s.cLeft] at e
    simpa [hx a] using congrArg χ e

variable (χ : s.W →* ℂ)

lemma below : s.W ≤ s.twisted χ := by
  intro x hx a
  have e : s.c x a = 1 := Subtype.ext (commutatorElement_eq_one_iff_commute.mpr
    (toCenter (s.hi hx) a))
  rw [e, map_one]

instance : (s.twisted χ).Normal where
  conj_mem x hx y := by
    rw [show y*x*y⁻¹ = ⁅y,x⁆ * x by rw [commutatorElement_def]; group]
    exact (s.twisted χ).mul_mem (s.below χ (s.lo _ _)) hx

instance : CommGroup (G ⧸ s.twisted χ) where
  mul_comm := by
    intro a b
    obtain ⟨x,rfl⟩ := mk'_surjective (s.twisted χ) a
    obtain ⟨y,rfl⟩ := mk'_surjective (s.twisted χ) b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact eq_one_iff _ |>.mpr (s.below χ (s.lo x y))

abbrev proj := mk' (s.twisted χ)

lemma move_left {x y : G} (h : s.proj χ x = s.proj χ y) (a : G) :
    χ (s.c x a) = χ (s.c y a) := by
  have he : x*y⁻¹ ∈ s.twisted χ := by
    rw [← QuotientGroup.eq_one_iff]
    change s.proj χ _ = _
    rw [map_mul, map_inv, h, mul_inv_cancel]
  rw [← one_mul (χ (s.c y a)), ← he a, ← map_mul, ← s.cLeft, inv_mul_cancel_right]

lemma move_right {x y : G} (h : s.proj χ x = s.proj χ y) (a : G) :
    χ (s.c a x) = χ (s.c a y) := by
  have e b : s.c a b = (s.c b a)⁻¹ := Subtype.ext (flip _ _)
  rw [e x, e y]
  apply mul_right_cancel₀ (show χ (s.c y a) ≠ 0 from
    isUnit_iff_ne_zero.mp ((Group.isUnit _).map χ))
  rw [← s.move_left χ h, ← map_mul, inv_mul_cancel, map_one,
    s.move_left χ h, ← map_mul, inv_mul_cancel, map_one]

end QuadraticTPP.Layer
