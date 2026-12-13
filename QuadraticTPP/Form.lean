import QuadraticTPP.Layer

/-! The subgroup of central products and its polarization. -/
noncomputable section
namespace QuadraticTPP
open Subgroup
variable {G : Type*} [Group G]

def TPP (X Y Z : Subgroup G) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x*y*z = 1 → x = 1 ∧ y = 1 ∧ z = 1

structure Form (G : Type*) [Group G] extends Layer G where
  X : Subgroup G
  Y : Subgroup G
  Z : Subgroup G

namespace Form
variable (t : Form G)

def base : t.X × t.Y × t.Z →* G ⧸ t.W :=
  MonoidHom.mk' (fun v => t.π (v.1.val * v.2.1.val * v.2.2.val)) (by
    intro v w
    simp only [Prod.fst_mul, Prod.snd_mul, coe_mul, map_mul]
    ac_rfl)

abbrev V := t.base.ker

def a : t.V →* G := MonoidHom.mk' (fun v => v.val.1.val) (fun _ _ => rfl)
def b : t.V →* G := MonoidHom.mk' (fun v => v.val.2.1.val) (fun _ _ => rfl)
def c' : t.V →* G := MonoidHom.mk' (fun v => v.val.2.2.val) (fun _ _ => rfl)

def q (v : t.V) : t.W :=
  ⟨t.a v * t.b v * t.c' v, QuotientGroup.eq_one_iff _ |>.mp v.property⟩

lemma aniso (h : TPP t.X t.Y t.Z) (v : t.V) : t.q v = 1 ↔ v = 1 := by
  constructor
  · intro e
    obtain ⟨u, w, z⟩ := h _ v.val.1.property _ v.val.2.1.property _ v.val.2.2.property
      (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext (Subtype.ext u) (Prod.ext (Subtype.ext w) (Subtype.ext z)))
  · rintro rfl
    apply Subtype.ext
    simp [q]

def B (v w : t.V) : t.W :=
  t.c (t.a w * t.b w) (t.c' v) * t.c (t.a w) (t.b v)

lemma B_mul (u v w : t.V) : t.B (u*v) w = t.B u w * t.B v w := by
  simp only [B, map_mul, t.toLayer.cRight]
  ac_rfl

lemma polar (v w : t.V) : t.q (v*w) = t.B v w * (t.q v * t.q w) := by
  apply Subtype.ext
  simp only [q, B, coe_mul, map_mul]
  let x := t.a v
  let y := t.b v
  let z := t.c' v
  let u := t.a w
  let r := t.b w
  let s := t.c' w
  change x*u * (y*r) * (z*s) =
    (t.c (u*r) z).val * (t.c u y).val * (x*y*z * (u*r*s))
  rw [show x*u * (y*r) * (z*s) = x*(u*y)*r*z*s by group, t.toLayer.shuffle u y,
      ← mul_assoc x, (t.toLayer.center (t.c u y) x).symm.eq]
  simp only [mul_assoc]
  rw [← mul_assoc u r, ← mul_assoc (u*r) z s, t.toLayer.shuffle (u*r) z]
  simp only [mul_assoc]
  have e := t.toLayer.center (t.c (u*r) z)
  rw [← mul_assoc y, (e y).symm.eq, mul_assoc (t.c (u*r) z).val,
    ← mul_assoc x, (e x).symm.eq, mul_assoc (t.c (u*r) z).val,
    ← mul_assoc (t.c u y).val, (e _).symm.eq]
  simp only [mul_assoc]

end Form
end QuadraticTPP
