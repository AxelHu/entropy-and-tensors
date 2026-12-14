import CharacterProfile.Transfer

/-! Right cosets on the first axis and transversal on the second.
No direct product assumption on X,Y,W. -/
noncomputable section
namespace CharacterProfile
open QuadraticTPP Subgroup DigitTPP QuotientGroup
open scoped Classical commutatorElement
variable {G I J L : Type*} [Group G] (s : Layer G) (X Y : Subgroup G)

abbrev rep := Set.range (fun y : Y => Quotient.mk (rightRel X) y.val)
def second (j : rep X Y) : Y := j.property.choose

lemma chosen (j : rep X Y) : Quotient.mk (rightRel X) (second X Y j).val = j.val :=
  j.property.choose_spec

lemma unique (i i' : X) (j j' : rep X Y) :
    X.subtype i * (X.subtype i')⁻¹ *
      (Y.subtype (second X Y j) * (Y.subtype (second X Y j'))⁻¹) = 1 → i = i' ∧ j = j' := by
  intro h
  have e : j = j' := by
    refine Subtype.ext ?_
    rw [← chosen X Y j,← chosen X Y j',eq_comm]
    apply Quotient.sound
    apply rightRel_apply.mpr
    have hh := eq_inv_of_mul_eq_one_right h
    change Y.subtype (second X Y j) * (Y.subtype (second X Y j'))⁻¹ ∈ X
    rw [hh]
    exact X.inv_mem (X.mul_mem i.property (X.inv_mem i'.property))
  subst j'
  rw [mul_inv_cancel,mul_one] at h
  exact ⟨Subtype.ext (mul_inv_eq_one.mp h),rfl⟩

def host := X ⊔ (Y ⊔ s.W)
abbrev extra := Quotient (rightRel (host s X Y))

lemma factor {a : G} (ha : a ∈ host s X Y) :
    ∃ (x : X) (j : rep X Y) (w : s.W), x.val * (second X Y j).val * w.val = a := by
  haveI : (Y ⊔ s.W).Normal := by
    constructor
    intro z hz g
    rw [show g*z*g⁻¹ = ⁅g,z⁆ * z by rw [commutatorElement_def]; group]
    exact mul_mem ((show s.W ≤ Y ⊔ s.W from le_sup_right) (s.lo g z)) hz
  obtain ⟨x,hx,b,hb,rfl⟩ := mem_sup_of_normal_right.mp ha
  obtain ⟨y,hy,w,hw,rfl⟩ := mem_sup_of_normal_right.mp hb
  let j : rep X Y := ⟨Quotient.mk (rightRel X) y,⟨⟨y,hy⟩,rfl⟩⟩
  have eq : Quotient.mk (rightRel X) (second X Y j).val = Quotient.mk (rightRel X) y :=
    chosen X Y _
  have he := rightRel_apply.mp (Quotient.exact eq)
  refine ⟨⟨_,X.mul_mem hx he⟩,j,⟨w,hw⟩,?_⟩
  simp [mul_assoc]

theorem coverage [Finite G] :
    Nat.card G ≤ Nat.card X * Nat.card (rep X Y) * Nat.card s.W * Nat.card (extra s X Y) := by
  let f := fun t : ((X × rep X Y) × s.W) × extra s X Y =>
    t.1.1.1.val * (second X Y t.1.1.2).val * t.1.2.val * t.2.out
  have onto : Function.Surjective f := by
    intro a
    let t := Quotient.mk (rightRel (host s X Y)) a
    have ha : a * t.out⁻¹ ∈ host s X Y :=
      rightRel_apply.mp (Quotient.exact (Quotient.out_eq t))
    obtain ⟨x,y,w,eq⟩ := factor s X Y ha
    exact ⟨(((x,y),w),t),by simp only [f,eq,inv_mul_cancel_right]⟩
  simpa only [Nat.card_prod] using Nat.card_le_card_of_surjective f onto

theorem enlarge {H : Subgroup G} {x : I → G} {y : J → G} {z : L → G}
    (hx : ∀ i, x i ∈ H) (hy : ∀ j, y j ∈ H) (hz : ∀ k, z k ∈ H)
    (h : UniqueTriple x y z) :
    UniqueTriple (fun t : I × Quotient (rightRel H) => x t.1 * t.2.out) y z := by
  rintro ⟨i,r⟩ ⟨i',r'⟩ j j' k k' e
  dsimp only at e
  have mem : r.out * r'.out⁻¹ ∈ H := by
    have a := H.mul_mem (hy j) (H.inv_mem (hy j'))
    have b := H.mul_mem (hz k) (H.inv_mem (hz k'))
    have q := H.inv_mem (H.mul_mem a b)
    rw [mul_assoc _ (y j * _) (z k * _)] at e
    rw [← eq_inv_of_mul_eq_one_left e] at q
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using
      H.mul_mem (H.mul_mem (H.inv_mem (hx i)) q) (hx i')
  have eq : r' = r := by
    have hm := Quotient.sound (rightRel_apply.mpr mem)
    simpa only [Quotient.out_eq] using hm
  subst r'
  rw [mul_inv_rev,← mul_assoc (x i * _) r.out⁻¹,mul_inv_cancel_right] at e
  obtain ⟨e₁,e₂,e₃⟩ := h _ _ _ _ _ _ e
  exact ⟨Prod.ext e₁ rfl,e₂,e₃⟩

end CharacterProfile
