import PowerCover.Law
import QuadraticTPP.Form

/-! Both sections of a power endomorphism inherit the subgroup triple property. -/
namespace PowerCover
open Subgroup QuadraticTPP ClassThree
variable {G : Type*} [Group G] {X Y Z : Subgroup G}

theorem abelian_bound [Finite G] (comm : ∀ x y : G, Commute x y)
    (h : TPP X Y Z) :
    Nat.card X * Nat.card Y * Nat.card Z ≤ Nat.card G := by
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := comm }
  rw [mul_assoc, ← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective
    (fun v : X × Y × Z => v.1.val * v.2.1.val * v.2.2.val)
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ e
  change x.val * y.val * z.val = a.val * b.val * c.val at e
  obtain ⟨h₁,h₂,h₃⟩ := h _ (X.mul_mem x.property (X.inv_mem a.property))
    _ (Y.mul_mem y.property (Y.inv_mem b.property))
    _ (Z.mul_mem z.property (Z.inv_mem c.property)) (by
      rw [← mul_inv_eq_one.mpr e]
      simp only [mul_inv_rev]
      ac_rfl)
  exact Prod.ext (Subtype.ext (mul_inv_eq_one.mp h₁))
    (Prod.ext (Subtype.ext (mul_inv_eq_one.mp h₂)) (Subtype.ext (mul_inv_eq_one.mp h₃)))

lemma restricted (N : Subgroup G) (h : TPP X Y Z) :
    TPP (X.subgroupOf N) (Y.subgroupOf N) (Z.subgroupOf N) := by
  intro x hx y hy z hz e
  obtain ⟨a,b,c⟩ := h x.val hx y.val hy z.val hz (congrArg Subtype.val e)
  exact ⟨Subtype.ext a, Subtype.ext b, Subtype.ext c⟩

def image (f : G →* G) (A : Subgroup G) : Subgroup f.range :=
  (A.map f).subgroupOf f.range

lemma image_size (f : G →* G) (A : Subgroup G) :
    Nat.card A = Nat.card (image f A) * Nat.card (A.subgroupOf f.ker) := by
  have le : A.map f ≤ f.range := by
    rintro _ ⟨a,_,rfl⟩
    exact ⟨_, rfl⟩
  have e : (f.comp A.subtype).ker = f.ker.subgroupOf A := rfl
  rw [image, within_of_le le, within, inf_comm, ← within,
    ← e, split (f.comp A.subtype)]
  simp [MonoidHom.range_comp]

lemma projected (f : G →* G) (n : ℕ) (hf : ∀ x, f x = x^n) (h : TPP X Y Z) :
    TPP (image f X) (image f Y) (image f Z) := by
  have aux (A : Subgroup G) (x : f.range) (hx : x ∈ image f A) : x.val ∈ A := by
    obtain ⟨a, ha, e⟩ := (show x.val ∈ A.map f from hx)
    rw [← e, hf]
    exact A.pow_mem ha _
  intro x hx y hy z hz e
  obtain ⟨a,b,c⟩ := h _ (aux _ _ hx) _ (aux _ _ hy) _ (aux _ _ hz)
    (congrArg Subtype.val e)
  exact ⟨Subtype.ext a, Subtype.ext b, Subtype.ext c⟩

end PowerCover
