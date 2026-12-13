import QuadraticTPP.Form
import QuadraticTPP.Phase

/-! A phase contributing to the sum kills central translations on all three coordinates. -/
noncomputable section
namespace QuadraticTPP.Form
open Subgroup ClassThree
open scoped commutatorElement
variable {G : Type*} [Group G] (t : Form G) (χ : t.W →* ℂ)

lemma phase : quadratic (χ ∘ t.q) := by
  intro u v w
  simp only [Function.comp_apply, t.polar, t.B_mul, map_mul]
  ac_rfl

lemma q_one : t.q 1 = 1 := by
  apply Subtype.ext
  simp [q]

variable [Fintype t.V] (h : (∑ v, χ (t.q v)) ≠ 0)
include h

lemma null (v : t.V) (ha : t.a v ∈ t.W) (hb : t.b v ∈ t.W) :
    v ∈ rad (χ ∘ t.q) := by
  apply period _ h (c := χ (t.q v))
  intro y
  have e : t.B y v = 1 := by
    have c1 : t.c (t.a v * t.b v) (t.c' y) = 1 := Subtype.ext
      (commutatorElement_eq_one_iff_commute.mpr (toCenter (t.hi (t.W.mul_mem ha hb)) _))
    have c2 : t.c (t.a v) (t.b y) = 1 := Subtype.ext
      (commutatorElement_eq_one_iff_commute.mpr (toCenter (t.hi ha) _))
    rw [B, c1, c2, mul_one]
  simp [t.polar, e]

lemma central (x : t.W) (hx : x.val ∈ t.X ∨ x.val ∈ t.Y ∨ x.val ∈ t.Z) :
    χ x = 1 := by
  have aux (v : t.V) (a : t.a v ∈ t.W) (b : t.b v ∈ t.W) : χ (t.q v) = 1 := by
    have k := t.null χ h v a b 1
    simpa [t.q_one] using k
  have mk : t.π x.val = 1 := QuotientGroup.eq_one_iff _ |>.mpr x.property
  rcases hx with hx | hx | hx
  · let v : t.V := ⟨(⟨x.val,hx⟩, 1, 1), by
      change t.π (x.val * 1 * 1) = 1
      simp only [mul_one]; exact mk⟩
    have e : t.q v = x := Subtype.ext (by
      change x.val * 1 * 1 = x.val
      simp)
    rw [← e]
    exact aux v x.property t.W.one_mem
  · let v : t.V := ⟨(1, ⟨x.val,hx⟩, 1), by
      change t.π (1 * x.val * 1) = 1
      simp only [mul_one, one_mul]; exact mk⟩
    have e : t.q v = x := Subtype.ext (by
      change 1 * x.val * 1 = x.val
      simp)
    rw [← e]
    exact aux v t.W.one_mem x.property
  · let v : t.V := ⟨(1, 1, ⟨x.val,hx⟩), by
      change t.π (1 * 1 * x.val) = 1
      simp only [one_mul]; exact mk⟩
    have e : t.q v = x := Subtype.ext (by
      change 1 * 1 * x.val = x.val
      simp)
    rw [← e]
    exact aux v t.W.one_mem t.W.one_mem

lemma swap (u v : t.V) : χ (t.q (u*v)) = χ (t.q (v*u)) := by
  have r := t.null χ h ⁅v⁻¹,u⁻¹⁆ (by rw [map_commutatorElement]; exact t.lo _ _)
    (by rw [map_commutatorElement]; exact t.lo _ _)
  have k := r (u*v)
  have e : u*v*⁅v⁻¹,u⁻¹⁆ = v*u := by rw [commutatorElement_def]; group
  rw [e] at k
  exact k.symm

end QuadraticTPP.Form
