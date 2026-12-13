import QuadraticTPP.Form

/-! From arbitrary quadratic pencils to subgroup triples. -/
noncomputable section
namespace QuadraticTPP
open Subgroup
open scoped commutatorElement

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

structure Pencil (V W : Type*) [AddCommGroup V] [AddCommGroup W] where
  q : V → W
  B : V → V → W
  left : ∀ x y z, B (x+y) z = B x z + B y z
  right : ∀ x y z, B x (y+z) = B x y + B x z
  pol : ∀ x y, q (x+y) = q x + q y + B x y

namespace Pencil

variable (d : Pencil V W)

@[simp] lemma zleft (x : V) : d.B 0 x = 0 :=
  (add_right_cancel (b := d.B 0 x) (a := d.B 0 x) (c := 0)
    (by simpa only [zero_add] using (d.left 0 0 x).symm))

@[simp] lemma zright (x : V) : d.B x 0 = 0 := by
  have h := d.right x 0 0
  simpa using h.symm

@[simp] lemma zq : d.q 0 = 0 := by
  have h := d.pol 0 0
  simpa using h.symm

@[simp] lemma nleft (x y : V) : d.B (-x) y = -d.B x y := by
  have h := d.left (-x) x y
  exact eq_neg_of_add_eq_zero_left (by simpa using h.symm)

@[ext] structure E (d : Pencil V W) where
  x : V
  y : V
  t : W

instance : One d.E := ⟨⟨0,0,0⟩⟩
instance : Mul d.E := ⟨fun a b => ⟨a.x+b.x, a.y+b.y, a.t+b.t+d.B a.x b.y⟩⟩
instance : Inv d.E := ⟨fun a => ⟨-a.x, -a.y, -a.t+d.B a.x a.y⟩⟩

@[simp] lemma mx (a b : d.E) : (a*b).x = a.x+b.x := rfl
@[simp] lemma my (a b : d.E) : (a*b).y = a.y+b.y := rfl
@[simp] lemma mt (a b : d.E) : (a*b).t = a.t+b.t+d.B a.x b.y := rfl
@[simp] lemma ix (a : d.E) : (a⁻¹).x = -a.x := rfl
@[simp] lemma iy (a : d.E) : (a⁻¹).y = -a.y := rfl
@[simp] lemma it (a : d.E) : (a⁻¹).t = -a.t+d.B a.x a.y := rfl
@[simp] lemma ox : (1 : d.E).x = 0 := rfl
@[simp] lemma oy : (1 : d.E).y = 0 := rfl
@[simp] lemma ot : (1 : d.E).t = 0 := rfl

instance : Group d.E where
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_assoc a b c := by
    ext <;> simp [add_assoc, d.left, d.right]
    ac_rfl
  inv_mul_cancel a := by
    ext <;> simp

def π : d.E →* Multiplicative (V × V) :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd (a.x, a.y)) (fun _ _ => rfl)

theorem low : commutator d.E ≤ center d.E := by
  have hk : commutator d.E ≤ d.π.ker := by
    apply commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  intro x hx
  have h : (x.x, x.y) = (0,0) := hk hx
  rw [Prod.mk.injEq] at h
  apply mem_center_iff.mpr
  intro y
  apply E.ext
  · change y.x + x.x = x.x + y.x
    exact add_comm _ _
  · change y.y + x.y = x.y + y.y
    exact add_comm _ _
  · change y.t+x.t+d.B y.x x.y = x.t+y.t+d.B x.x y.y
    simp [h.1,h.2,add_comm]

theorem size : Nat.card d.E = Nat.card V ^ 2 * Nat.card W := by
  let e : d.E ≃ (V × V) × W :=
    ⟨fun a => ((a.x,a.y),a.t),fun a => ⟨a.1.1,a.1.2,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, sq]

end Pencil
end QuadraticTPP
