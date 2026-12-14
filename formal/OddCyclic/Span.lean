import OddCyclic.Tag

/-! # Odd-order products of units fit inside the sum of the augmentation spans -/
namespace OddCyclic
variable {R : Type*} [CommRing R] [Finite R]

lemma tagged {I : AddSubgroup R} (h : Closed I) (a : I) :
    ∃ u v : R, u-1 ∈ I ∧ v-1 ∈ I ∧ (u*v)^2=1 ∧ 2*u-u*v=2*(a:R)+1 := by
  obtain ⟨u,s,i,j,k,e,q⟩ := tag h (show ((a:R)+1)-1 ∈ I by simp)
  let f : I → I := fun d => ⟨u*((d:R)+1)-1, h.prod i (by simp)⟩
  have inj : Function.Injective f := by
    intro d r b
    have v := congrArg (fun z : I => (z:R)) b
    exact Subtype.ext (add_right_cancel (k.mul_left_cancel (sub_left_inj.mp v)))
  obtain ⟨v,eq⟩ := Finite.surjective_of_injective inj ⟨s-1,j⟩
  have ve : u * ((v:R)+1) = s :=
    sub_left_inj.mp (congrArg (fun z : I => (z:R)) eq)
  exact ⟨u,(v:R)+1,i,by simp,by rw [ve,sq,e],by rw [ve,q];ring⟩

omit [Finite R] in
lemma recover {a b : R} {m : ℕ} (ho : Odd m) (ha : a^m=1) (hb : b^m=1)
    (hs : a^2=b^2) : a=b := by
  obtain ⟨k,rfl⟩ := ho.exists_bit1
  rw [pow_succ,pow_mul] at ha hb
  rw [hs] at ha
  exact (IsUnit.of_mul_eq_one _ ha).mul_left_cancel (ha.trans hb.symm)

omit [Finite R] in
lemma add_card (U V : AddSubgroup R) :
    Nat.card (U ⊔ V : AddSubgroup R) * Nat.card (U ⊓ V : AddSubgroup R) =
    Nat.card U * Nat.card V := by
  have e := ClassThree.inter_card (AddSubgroup.toSubgroup U) (AddSubgroup.toSubgroup V)
  rw [← map_sup,← map_inf] at e
  exact e

theorem unitSpan (U V : AddSubgroup R) (h : Closed U) (k : Closed V)
    (T : Set R) (fac : ∀ c ∈ T, ∃ p q : R, p-1 ∈ U ∧ q-1 ∈ V ∧ p*q=c)
    {m : ℕ} (ho : Odd m) (hm : ∀ c ∈ T, c^m=1)
    (two : Function.Injective (fun x : R => 2*x)) :
    Nat.card T ≤ Nat.card (U ⊔ V : AddSubgroup R) := by
  let D := U ⊓ V
  choose p q hp hq prod using (fun c : T => fac c c.property)
  choose u v hu hv s tag using (tagged (h.meet k))
  let F : T × D → U × V := fun z =>
    (⟨p z.1*u z.2 - 1,h.prod (hp z.1) (hu z.2).1⟩,
     ⟨q z.1*v z.2 - 1,k.prod (hq z.1) (hv z.2).2⟩)
  have inj : Function.Injective F := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have ep : p a*u x = p b*u y := sub_left_inj.mp
      (congrArg (fun z : U × V => (z.1 : R)) e)
    have eq : q a*v x = q b*v y := sub_left_inj.mp
      (congrArg (fun z : U × V => (z.2 : R)) e)
    have mix : (a:R)*(u x*v x) = (b:R)*(u y*v y) := by
      rw [←prod,←prod,mul_mul_mul_comm (p a),ep,eq,mul_mul_mul_comm (p b)]
    have dbl := congrArg (fun z : R => z^2) mix
    dsimp only at dbl
    rw [mul_pow,s,mul_one,mul_pow,s,mul_one] at dbl
    obtain rfl : a=b := Subtype.ext (recover ho (hm a a.property) (hm b b.property) dbl)
    have un : IsUnit (p a * q a) := by
      rw [prod]
      obtain ⟨n,en⟩ := ho.exists_bit1
      have b' := hm a a.property
      rw [en,pow_succ'] at b'
      exact IsUnit.of_mul_eq_one _ b'
    have eu := (isUnit_of_mul_isUnit_left un).mul_left_cancel ep
    have ev := (isUnit_of_mul_isUnit_right un).mul_left_cancel eq
    have ex : 2*(x:R)+1=2*(y:R)+1 := by rw [←tag,←tag,eu,ev]
    obtain rfl : x=y := Subtype.ext (two (add_right_cancel ex))
    rfl
  have hcard := Nat.card_le_card_of_injective F inj
  rw [Nat.card_prod,Nat.card_prod,←add_card] at hcard
  exact Nat.le_of_mul_le_mul_right hcard (Nat.card_pos (α := D))

end OddCyclic
