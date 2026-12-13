import DigitTPP.Color

/-! A finite penalty even for classes defined by subgroups which are not normal. -/
namespace DigitTPP
variable {G I J K C D : Type*} [Group G] [Finite G] [Finite I] [Finite J] [Finite K]
    {x : I → G} {y : J → G} {z : K → G} [Nonempty K]

theorem price (h : UniqueTriple x y z) [Finite C] [Nonempty C] [Finite D]
    (p : I → C) (q : K → D)
    (cross : ∀ i i' k k', p i = p i' → q k = q k' →
      Commute (x i * (x i')⁻¹) (z k * (z k')⁻¹)) :
    Nat.card I * Nat.card J * Nat.card K +
      Nat.card I * Nat.card J * ((Nat.card C-1)*Nat.card D) ≤
      Nat.card C * Nat.card D * Nat.card G := by
  classical
  obtain ⟨o⟩ := ‹Nonempty C›
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have pre (d : D) : ∃ a : K, ∀ k, q k = d → q a = d := by
    by_cases hd : ∃ k, q k = d
    · exact ⟨hd.choose,fun _ _ => hd.choose_spec⟩
    · exact ⟨k₀,fun k hk => (hd ⟨k,hk⟩).elim⟩
  choose a ha using pre
  let L := {c : C // c ≠ o}
  let f (t : (I × J) × K) : (C × D) × G :=
    ((p t.1.1, q t.2), (x t.1.1)⁻¹ * (z (a (q t.2)) * (z t.2)⁻¹) * y t.1.2)
  let g (s : (I × J) × (L × D)) : (C × D) × G :=
    ((Equiv.swap o (p s.1.1) s.2.1.val,s.2.2), (x s.1.1)⁻¹ * y s.1.2)
  have disjoint (t : (I × J) × K) (s : (I × J) × (L × D)) : f t ≠ g s := by
    rcases t with ⟨⟨i,j⟩,k⟩
    rcases s with ⟨⟨i',j'⟩,c,d⟩
    intro e
    simp only [f,g,Prod.mk.injEq] at e
    obtain ⟨rfl,_,_⟩ := meet_pair h _ _ _ _ _ _ e.2
    exact c.property ((Equiv.swap o (p i)).injective
      (e.1.1.symm.trans (Equiv.swap_apply_left _ _).symm))
  rw [← avoid_card o, ← Nat.card_prod, ← Nat.card_prod, ← Nat.card_prod,
    ← Nat.card_prod, ← Nat.card_prod, ← Nat.card_sum, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective (Sum.elim f g)
  rintro (⟨⟨i,j⟩,k⟩ | ⟨⟨i,j⟩,c,d⟩) (⟨⟨i',j'⟩,k'⟩ | ⟨⟨i',j'⟩,c',d'⟩) e
  · simp only [Sum.elim_inl,f,Prod.mk.injEq] at e
    obtain ⟨⟨u,v⟩,w⟩ := e
    rw [← v] at w
    obtain ⟨rfl,rfl,rfl⟩ := meet h i i' j j' k k' (a (q k))
      (cross _ _ _ _ u ((ha _ k rfl).trans v)) w
    rfl
  · exact (disjoint _ _ e).elim
  · exact (disjoint _ _ e.symm).elim
  · simp only [Sum.elim_inr,g,Prod.mk.injEq] at e
    obtain ⟨⟨u,rfl⟩,w⟩ := e
    obtain ⟨rfl,rfl,_⟩ := meet_pair h i i' j j' k₀ k₀ (by simpa using w)
    have : c = c' := Subtype.ext ((Equiv.swap o (p i)).injective u)
    rw [this]

theorem subgroup_price (h : UniqueTriple x y z) (A B : Subgroup G)
    (cross : ∀ a ∈ A, ∀ b ∈ B, Commute a b) :
    Nat.card I * Nat.card J * Nat.card K +
      Nat.card I * Nat.card J * ((A.index-1)*B.index) ≤ A.index * B.index * Nat.card G := by
  rw [A.index_eq_card,B.index_eq_card]
  apply price h (fun i => (↑((x i)⁻¹) : G ⧸ A)) (fun k => (↑((z k)⁻¹) : G ⧸ B))
  intro i i' k k' e f
  exact cross _ (by simpa using QuotientGroup.eq.mp e) _ (by simpa using QuotientGroup.eq.mp f)

end DigitTPP
