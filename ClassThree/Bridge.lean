import ClassThree.Reduce

/-! # Factorizations at equality -/
namespace ClassThree
open Subgroup
variable {G : Type*} [Group G] {A B C D N : Subgroup G}

def Bridge (A B C : Subgroup G) (t : G) : Prop :=
  ∃ y ∈ A ⊓ C, ∃ z ∈ B ⊓ C, y*z=t

def Fill (A B C D : Subgroup G) : Prop :=
  ∀ t ∈ C ⊓ D, Bridge A B C t ∧ Bridge A B D t

lemma Bridge.flip {t : G} (h : Bridge A B C t⁻¹) : Bridge B A C t := by
  obtain ⟨y,hy,z,hz,e⟩ := h
  exact ⟨z⁻¹,(B ⊓ C : Subgroup G).inv_mem hz,y⁻¹,(A ⊓ C : Subgroup G).inv_mem hy,
    by rw [← mul_inv_rev,e,inv_inv]⟩

lemma Fill.left (h : Fill A B C D) : Fill B A C D :=
  fun t ht => let r := h t⁻¹ ((C ⊓ D : Subgroup G).inv_mem ht)
              ⟨r.1.flip,r.2.flip⟩

lemma Fill.right (h : Fill A B C D) : Fill A B D C :=
  fun t ht => (h t ⟨ht.2,ht.1⟩).symm

lemma Fill.restrict (M : Subgroup G) (hm : C ⊓ D ≤ M)
    (h : Fill (A.subgroupOf M) (B.subgroupOf M) (C.subgroupOf M) (D.subgroupOf M)) :
    Fill A B C D := by
  intro t ht
  obtain ⟨⟨y,hy,z,hz,e⟩,⟨p,hp,q,hq,u⟩⟩ := h ⟨t,hm ht⟩ ⟨ht.1,ht.2⟩
  exact ⟨⟨y,hy,z,hz,congrArg Subtype.val e⟩,⟨p,hp,q,hq,congrArg Subtype.val u⟩⟩

lemma Fill.lift [N.Normal] (b : N ≤ B) (c : N ≤ C) (d : N ≤ D)
    (h : let r := QuotientGroup.mk' N
         Fill (A.map r) (B.map r) (C.map r) (D.map r)) :
    Fill A B C D := by
  let r := QuotientGroup.mk' N
  have back {H : Subgroup G} (v : N ≤ H) {t : G} (u : r t ∈ H.map r) : t ∈ H := by
    change t ∈ (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) at u
    simpa [comap_map_eq,sup_eq_left.mpr v] using u
  have aux {H : Subgroup G} {t : G} (v : N ≤ H)
      (k : Bridge (A.map r) (B.map r) (H.map r) (r t)) : Bridge A B H t := by
    obtain ⟨u,hu,w,hw,e⟩ := k
    obtain ⟨y,hy,rfl⟩ := hu.1
    have ee : r (y⁻¹*t) = w := by rw [map_mul,map_inv,←e,inv_mul_cancel_left]
    rw [←ee] at hw
    exact ⟨y,⟨hy,back v hu.2⟩,y⁻¹*t,⟨back b hw.1,back v hw.2⟩,mul_inv_cancel_left _ _⟩
  intro t ht
  obtain ⟨f,g⟩ := h (r t) ⟨⟨t,ht.1,rfl⟩,⟨t,ht.2,rfl⟩⟩
  exact ⟨aux c f,aux d g⟩

variable [Finite G]

lemma wt_eq {H K : Subgroup G} (le : H ≤ K) (eq : wt K ≤ wt H) : H = K := by
  apply eq_of_le_of_card_ge le
  exact_mod_cast (Real.log_le_log_iff (pos K) (pos H)).mp eq

lemma fill_gain {H K E : Subgroup G} (le : H ≤ K)
    (eq : wt K - wt H ≤ wt (K ⊓ E) - wt (H ⊓ E)) {k : G} (hk : k ∈ K) :
    ∃ h ∈ H, ∃ a ∈ K ⊓ E, h*a=k := by
  classical
  let f : H × (K ⊓ E : Subgroup G) → K := fun x =>
    ⟨x.1.val*x.2.val,K.mul_mem (le x.1.property) x.2.property.1⟩
  let q := Function.invFun f
  have t (x) : f (q (f x)) = f x := Function.invFun_eq ⟨x,rfl⟩
  have u (x) : (q (f x)).1.val⁻¹ * x.1.val ∈ H ⊓ E := by
    refine ⟨H.mul_mem (H.inv_mem (q (f x)).1.property) x.1.property,?_⟩
    have v : (q (f x)).1.val * (q (f x)).2.val = x.1.val * x.2.val :=
      congrArg Subtype.val (t x)
    have w : (q (f x)).1.val⁻¹ * x.1.val = (q (f x)).2.val / x.2.val := by
      rw [← mul_left_inj x.2.val,mul_assoc,←v,inv_mul_cancel_left,div_mul_cancel]
    rw [w]; exact E.div_mem (q (f x)).2.property.2 x.2.property.2
  let g : H × (K ⊓ E : Subgroup G) → K × (H ⊓ E : Subgroup G) :=
    fun x => (f x,⟨_,u x⟩)
  have inj : Function.Injective g := by
    intro x y e
    have v : f x = f y := congrArg Prod.fst e
    have w : (q (f x)).1.val⁻¹ * x.1.val = (q (f y)).1.val⁻¹ * y.1.val :=
      congrArg (fun s => s.2.val) e
    rw [v] at w
    have z := mul_left_cancel w
    have b : x.1.val*x.2.val = y.1.val*y.2.val := congrArg Subtype.val v
    rw [z] at b
    exact Prod.ext (Subtype.ext z) (Subtype.ext (mul_left_cancel b))
  have card : Nat.card (K × (H ⊓ E : Subgroup G)) ≤ Nat.card (H × (K ⊓ E : Subgroup G)) := by
    rw [Nat.card_prod,Nat.card_prod]
    have v : wt K + wt (H ⊓ E) ≤ wt H + wt (K ⊓ E) := by linarith
    unfold wt at v
    rw [← Real.log_mul (pos _).ne' (pos _).ne',← Real.log_mul (pos _).ne' (pos _).ne',
        Real.log_le_log_iff (mul_pos (pos _) (pos _)) (mul_pos (pos _) (pos _))] at v
    exact_mod_cast v
  obtain ⟨x,hx⟩ := (inj.bijective_of_nat_card_le card).2 (⟨k,hk⟩,1)
  exact ⟨x.1,x.1.property,x.2,x.2.property,congrArg (fun s => s.1.val) hx⟩

end ClassThree
