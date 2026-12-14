import ClassThree.Reduce

/-! # The second center and disjointness of the lifted planes -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G : Type*} [Group G] {A B : Subgroup G} {a b : G}

abbrev red (G : Type*) [Group G] := QuotientGroup.mk' (center G)

lemma extend {H : Type*} [Group H] {a' : H} (f : G →* H) (gen : A ⊔ B = ⊤)
    (ha : ∀ x ∈ A, Commute a' (f x)) (hb : ∀ x ∈ B, Commute a' (f x)) :
    ∀ x, Commute a' (f x) := by
  have h : A ⊔ B ≤ (centralizer {a'}).comap f := by
    apply sup_le
    · intro x hx
      exact mem_centralizer_iff.mpr fun y hy => (Set.mem_singleton_iff.mp hy).symm ▸ (ha x hx).eq
    · intro x hx
      exact mem_centralizer_iff.mpr fun y hy => (Set.mem_singleton_iff.mp hy).symm ▸ (hb x hx).eq
  rw [gen] at h
  exact fun x => mem_centralizer_iff.mp (h (mem_top x)) a' rfl

lemma guard (h : Clear A) (ha : a ∈ A) (hs : a ∈ second G) (hb : b ∈ A) : Commute a b :=
  commutatorElement_eq_one_iff_commute.mp
    (h _ (mulComm ha hb) (second_iff.mp hs b))

lemma redSec (ha : a ∈ second G) : red G a ∈ center (G ⧸ center G) := by
  apply mem_center_iff.mpr
  intro x
  obtain ⟨y,rfl⟩ := mk'_surjective (center G) x
  apply Eq.symm
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (second_iff.mp ha y)

lemma red_eq {x y : G} (he : red G x = red G y) (z : G) : ⁅x,z⁆ = ⁅y,z⁆ := by
  have h : x / y ∈ center G := QuotientGroup.eq_iff_div_mem.mp he
  have d : ⁅(x/y)*y,z⁆ = ⁅y,z⁆ := by
    have h1 := toCenter h y
    have h2 := toCenter h z
    rw [commutatorElement_def,commutatorElement_def,h1.eq,mul_inv_rev,
        mul_assoc y (x/y) z,h2.eq,←mul_assoc y z (x/y)]
    group
  rwa [div_mul_cancel] at d

lemma apart (ca : Clear A) (cb : Clear B) (gen : A ⊔ B = ⊤)
    (ha : a ∈ A) (hb : b ∈ B) (sa : a ∈ second G) (sb : b ∈ second G)
    (he : red G a = red G b) : a = 1 ∧ b = 1 := by
  have h : ∀ x, Commute a x := extend (MonoidHom.id G) gen
    (fun _ hx => guard ca ha sa hx) (fun x hx => by
      change Commute a x
      rw [← commutatorElement_eq_one_iff_commute,red_eq he x,
        commutatorElement_eq_one_iff_commute]
      exact guard cb hb sb hx)
  have e := ca _ ha (mem_center_iff.mpr fun x => (h x).symm.eq)
  rw [e,map_one] at he
  exact ⟨e,cb _ hb ((QuotientGroup.eq_one_iff _).mp he.symm)⟩

lemma pair_sec (ca : Clear A) (cb : Clear B) (gen : A ⊔ B = ⊤)
    (h : a ∈ A ⊓ B) (s : a ∈ second G) : a = 1 :=
  (apart ca cb gen h.1 h.2 s s rfl).1

lemma red_local (x y : G) {s t : G} (hs : s ∈ second G) (ht : t ∈ second G) :
    red G ⁅x*s,y*t⁆ = red G ⁅x,y⁆ := by
  have h : ⁅red G s, red G (y*t)⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr (toCenter (redSec hs) _)
  have k : ⁅red G x, red G t⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr (toCenter (redSec ht) _).symm
  rw [map_commutatorElement,map_mul,cpair' (h.symm ▸ (center _).one_mem),h,mul_one,
    map_mul,cpair (k.symm ▸ (center _).one_mem),k,mul_one,map_commutatorElement]

lemma pair_plane [Low G] (ca : Clear A) (cb : Clear B) (gen : A ⊔ B = ⊤)
    (ha : a ∈ plane A ⊓ plane B) (hb : b ∈ plane A ⊓ plane B) :
    Commute (red G a) (red G b) := by
  obtain ⟨x,hx,s,hs,es⟩ := mem_sup_of_normal_right.mp ha.1
  obtain ⟨y,hy,t,ht,et⟩ := mem_sup_of_normal_right.mp hb.1
  obtain ⟨u,hu,p,hp,ep⟩ := mem_sup_of_normal_right.mp ha.2
  obtain ⟨v,hv,q,hq,eq⟩ := mem_sup_of_normal_right.mp hb.2
  have L : red G ⁅a,b⁆ = red G ⁅x,y⁆ := es ▸ et ▸ red_local x y hs ht
  have R : red G ⁅a,b⁆ = red G ⁅u,v⁆ := ep ▸ eq ▸ red_local u v hp hq
  have e := (apart ca cb gen (mulComm hx hy) (mulComm hu hv) (low x y) (low u v)
    (L.symm.trans R)).1
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement,L,e,map_one]

end ClassThree
