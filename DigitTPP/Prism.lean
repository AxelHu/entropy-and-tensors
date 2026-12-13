import DigitTPP.Color

/-! The three signed products for an element normalizing a subgroup by inversion. -/
noncomputable section
namespace DigitTPP
variable {G I J K : Type*} [Group G] {x : I → G} {y : J → G} {z : K → G}

lemma circle (h : UniqueTriple x y z) : UniqueTriple y z x := by
  intro j j' k k' i i' e
  obtain ⟨u,v,w⟩ := h i i' j j' k k' (by rw [mul_assoc,mul_eq_one_comm];exact e)
  exact ⟨v,w,u⟩

structure Prism (A : Subgroup G) (t : G) (R : Type*) where
  rep : R → G
  a : G → A
  b : G → A
  r : G → R
  s : G → R
  marked : ∀ g, g = (a g).val * t * rep (r g)
  plain : ∀ g, g = (b g).val * rep (s g)

variable {A : Subgroup G} {t : G} {R : Type*}

def Prism.image (p : Prism A t R) (u : G × G × G) : R × R × R × A :=
  (p.r u.1,p.s u.2.1,p.s u.2.2,(p.a u.1)⁻¹ * p.b u.2.1 * p.b u.2.2)

def Prism.slot (p : Prism A t R) (x : I → G) (y : J → G) (z : K → G) (u : I × J × K) :
    R × R × R × A := p.image (x u.1,y u.2.1,z u.2.2)

def shift (w : R × R × R × A) : R × R × R × A :=
  (w.2.2.1,w.1,w.2.1,w.2.2.2)

lemma shift_inj : Function.Injective (shift (R:=R) (A:=A)) := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  simp only [shift,Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext h.2.2.1 (Prod.ext h.1 h.2.2.2))

lemma shift_cube (w : R × R × R × A) : shift (shift (shift w)) = w := rfl

lemma Prism.slot_inj (p : Prism A t R) [IsMulCommutative A] (h : UniqueTriple x y z) :
    Function.Injective (p.slot x y z) := by
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e
  simp only [slot,image,Prod.mk.injEq] at e
  obtain ⟨u,v,w,m⟩ := e
  have eq : p.a (x i') * (p.a (x i))⁻¹ * (p.b (y j) * (p.b (y j'))⁻¹) *
      (p.b (z k) * (p.b (z k'))⁻¹) = 1 := by
    rw [← mul_inv_eq_one.mpr m]
    simp only [mul_inv_rev,inv_inv,mul_assoc,mul_comm,mul_left_comm]
  have elm : x i' * (x i)⁻¹ * (y j * (y j')⁻¹) * (z k * (z k')⁻¹) = 1 := by
    have a := congrArg Subtype.val eq
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_one] at a
    rw [p.marked (x i'),p.marked (x i),p.plain (y j),p.plain (y j'),
        p.plain (z k),p.plain (z k'),u,v,w]
    simp only [mul_inv_rev]
    convert a using 1
    group
  obtain ⟨rfl,rfl,rfl⟩ := h _ _ _ _ _ _ elm
  rfl

end DigitTPP
