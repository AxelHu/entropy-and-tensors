import FlagPacking.Action

/-! Exact cardinalities in the converse construction. -/
namespace FlagPacking
open DigitTPP Finset MulAction
open Fintype (card)
open scoped Pointwise
variable {G Ω : Type*} [Group G] [Fintype G] [DecidableEq Ω] [Fintype Ω]
  [MulAction G Ω] {ω : Ω} {C : Finset Ω}

omit [Fintype Ω] in
lemma Regular.set_size (r : Regular G ω C) :
    card ↥(stabilizer G C) = C.card := by
  let f : ↥(stabilizer G C) → ↥C := fun g => ⟨(g : G) • ω,by
    have h := smul_mem_smul_finset (a := (g : G)) r.mark
    rwa [mem_stabilizer_iff.mp g.property] at h⟩
  have b : Function.Bijective f := by
    constructor
    · intro g h eq
      apply Subtype.ext
      exact (r.sharp _ _ (f h).property rfl).unique
        ⟨congrArg Subtype.val eq,mem_stabilizer_iff.mp g.property⟩
        ⟨rfl,mem_stabilizer_iff.mp h.property⟩
    intro t
    obtain ⟨g,⟨h₁,h₂⟩,_⟩ := r.sharp _ _ t.property rfl
    exact ⟨⟨g,mem_stabilizer_iff.mpr h₂⟩,Subtype.ext h₁⟩
  exact (Fintype.card_congr (Equiv.ofBijective f b)).trans (Fintype.card_coe _)

lemma Regular.group_size (r : Regular G ω C) :
    card G = C.card * (card Ω).choose C.card := by
  let f : G → Flags (univ : Finset Ω) C.card := fun g =>
    ⟨⟨g • C,mem_powersetCard.mpr ⟨subset_univ _,acted_size _ _⟩⟩,
     ⟨g • ω,smul_mem_smul_finset r.mark⟩⟩
  have b : Function.Bijective f := by
    constructor
    · intro g h eq
      exact (r.sharp _ _ (f h).2.property (acted_size h C)).unique
        ⟨congrArg (fun v => v.2.val) eq,congrArg (fun v => v.1.val) eq⟩
        ⟨rfl,rfl⟩
    rintro ⟨⟨D,hD⟩,⟨t,ht⟩⟩
    obtain ⟨g,⟨h₁,h₂⟩,_⟩ := r.sharp t D ht (mem_powersetCard.mp hD).2
    subst D t
    exact ⟨g,rfl⟩
  simpa only [flag_card,card_univ] using Fintype.card_congr (Equiv.ofBijective f b)

lemma Regular.point_size (r : Regular G ω C) :
    card ↥(stabilizer G ω) = (card Ω - 1).choose (C.card - 1) := by
  let A := (univ.erase ω).powersetCard (C.card-1)
  have mark (g : ↥(stabilizer G ω)) : ω ∈ (g : G) • C := by
    have h := smul_mem_smul_finset (a := (g : G)) r.mark
    rwa [mem_stabilizer_iff.mp g.property] at h
  let f : ↥(stabilizer G ω) → ↥A := fun g => ⟨((g : G) • C).erase ω,by
    rw [mem_powersetCard,card_erase_of_mem (mark g),acted_size]
    exact ⟨fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩,rfl⟩⟩
  have b : Function.Bijective f := by
    constructor
    · intro g h eq
      have e := congrArg (fun v => insert ω (v.val : Finset Ω)) eq
      change insert ω (((g : G) • C).erase ω) = insert ω (((h : G) • C).erase ω) at e
      rw [insert_erase (mark g),insert_erase (mark h)] at e
      apply Subtype.ext
      exact (r.sharp _ _ (mark h) (acted_size _ _)).unique
        ⟨mem_stabilizer_iff.mp g.property,e⟩ ⟨mem_stabilizer_iff.mp h.property,rfl⟩
    rintro ⟨D,hD⟩
    obtain ⟨u,v⟩ := mem_powersetCard.mp hD
    have a : ω ∉ D := fun q => (notMem_erase ω _) (u q)
    have d : (insert ω D).card = C.card := by
      rw [card_insert_of_notMem a,v,Nat.sub_add_cancel (card_pos.mpr ⟨ω,r.mark⟩)]
    obtain ⟨g,⟨h₁,h₂⟩,_⟩ := r.sharp ω (insert ω D) (mem_insert_self _ _) d
    refine ⟨⟨g,mem_stabilizer_iff.mpr h₁⟩,Subtype.ext ?_⟩
    change (g • C).erase ω = D
    rw [h₂,erase_insert a]
  have e := (Fintype.card_congr (Equiv.ofBijective f b)).trans (Fintype.card_coe _)
  unfold A at e
  rwa [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ] at e

theorem Regular.attains (r : Regular G ω C) :
    Sharp G ↥(stabilizer G ω) ↥(stabilizer G (FlagPacking.other ω C)) ↥(stabilizer G C) := by
  have c₁ := card_pos.mpr ⟨ω,r.mark⟩
  have c₂ := card_le_univ C
  have a : card ↥(stabilizer G ω) =
      minimum (card ↥(stabilizer G (FlagPacking.other ω C))) (card ↥(stabilizer G C)) := by
    rw [r.point_size,r.other.set_size,r.set_size,other_size r.mark,minimum]
    congr 1
    omega
  refine ⟨?_,a⟩
  have s := size_minimum (card Ω - C.card + 1) C.card c₁
  rw [show card Ω - C.card + 1 - 1 + C.card = card Ω by omega] at s
  unfold Packed
  rw [a,r.other.set_size,r.set_size,other_size r.mark,r.group_size,← s]
  unfold width
  rw [Nat.add_sub_cancel]
  ring

end FlagPacking
