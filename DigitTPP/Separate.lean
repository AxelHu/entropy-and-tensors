import DigitTPP.Prism

/-! Distinct products cannot give the same entry after cycling the colors. -/
noncomputable section
namespace DigitTPP
variable {G I J K : Type*} [Group G] {x : I → G} {y : J → G} {z : K → G}
variable {A : Subgroup G} {t : G} {R : Type*}

def Inverts (A : Subgroup G) (t : G) :=
  ∀ a : A, t * a.val * t⁻¹ = a.val⁻¹

lemma Prism.separate (p : Prism A t R) [IsMulCommutative A]
    (out : t ∉ A) (inv : Inverts A t) (h : UniqueTriple x y z)
    (v : I × J × K) (w : J × K × I) :
    p.slot x y z v ≠ shift (p.slot y z x w) := by
  rcases v with ⟨i,j,k⟩
  rcases w with ⟨j',k',i'⟩
  intro e
  simp only [slot,image,shift,Prod.mk.injEq] at e
  obtain ⟨u,v,w,m⟩ := e
  have eq : p.a (x i) * (p.b (x i') * (p.b (y j))⁻¹) * (p.a (y j'))⁻¹ *
      (p.b (z k') * (p.b (z k))⁻¹) = 1 := by
    rw [← mul_inv_eq_one.mpr m.symm]
    simp only [mul_inv_rev,inv_inv,mul_assoc,mul_comm,mul_left_comm]
  have elm : x i * (x i')⁻¹ * (y j * (y j')⁻¹) * (z k' * (z k)⁻¹) = 1 := by
    have a := congrArg Subtype.val eq
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_one] at a
    have c := inv ((p.b (x i'))⁻¹ * p.b (y j))
    simp only [Subgroup.coe_mul,Subgroup.coe_inv] at c
    have d : t * ((p.b (x i')).val⁻¹ * (p.b (y j)).val) * t⁻¹ =
        (p.b (x i')).val * (p.b (y j)).val⁻¹ := by
      rw [c]
      exact congrArg Subtype.val (show ((p.b (x i'))⁻¹ * p.b (y j))⁻¹ =
        p.b (x i') * (p.b (y j))⁻¹ by rw [mul_inv_rev,inv_inv,mul_comm])
    rw [p.marked (x i),p.plain (x i'),p.plain (y j),p.marked (y j'),
        p.plain (z k'),p.plain (z k),u,v,w]
    rw [← d] at a
    convert a using 1
    group
  obtain ⟨rfl,_,_⟩ := h _ _ _ _ _ _ elm
  have q := (p.marked (x i)).symm.trans (p.plain (x i))
  rw [u] at q
  have tt : t = (p.a (x i)).val⁻¹ * (p.b (x i)).val := by
    rw [← mul_right_cancel q]
    group
  exact out (tt ▸ A.mul_mem (A.inv_mem (p.a (x i)).property) (p.b (x i)).property)

end DigitTPP
