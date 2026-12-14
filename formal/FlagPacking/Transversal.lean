import FlagPacking.Action

/-! Sharpness is not needed if one takes transversals in the two set stabilizers. -/
namespace FlagPacking
open DigitTPP Finset MulAction
open Fintype (card)
open scoped Pointwise
variable {G Ω : Type*} [Group G] [Fintype G] [DecidableEq Ω] [Fintype Ω]
  [MulAction G Ω] {ω : Ω} {C : Finset Ω}

structure SectionAt (G : Type*) [Group G] [MulAction G Ω] (ω : Ω) (C : Finset Ω) where
  lift : ↥C → G
  fixes : ∀ t, lift t • C = C
  toMark : ∀ t, lift t • (t : Ω) = ω

omit [Fintype G] [Fintype Ω] in
lemma SectionAt.hit (s : SectionAt G ω C) (t : ↥C) :
    (s.lift t)⁻¹ • ω = (t : Ω) := (inv_smul_eq_iff.mpr (s.toMark t).symm)

omit [Fintype G] [Fintype Ω] in
lemma SectionAt.unique (s : SectionAt G ω C) (t t' : ↥C)
    (h : (s.lift t * (s.lift t')⁻¹) • ω = ω) : t = t' := by
  rw [mul_smul,s.hit] at h
  exact Subtype.ext (MulAction.injective (s.lift t) ((s.toMark t).trans h.symm))

omit [Fintype G] [Fintype Ω] in
lemma SectionAt.step (s : SectionAt G ω C) (t t' : ↥C) :
    (s.lift t * (s.lift t')⁻¹) • ω ∈ C := by
  rw [mul_smul,s.hit]
  have h := smul_mem_smul_finset (a := s.lift t) t'.property
  rwa [s.fixes] at h

omit [Fintype G] in
theorem sections (s : SectionAt G ω (other ω C)) (u : SectionAt G ω C) :
    UniqueTriple (fun v : stabilizer G ω => (v : G)) s.lift u.lift := by
  intro i i' j j' k k' e
  have h : (u.lift k * (u.lift k')⁻¹) • ω = (s.lift j' * (s.lift j)⁻¹) • ω := by
    have h₀ : ((i : G)*(i' : G)⁻¹) • ω = ω := mem_stabilizer_iff.mp (i*i'⁻¹).property
    have w : (s.lift j * (s.lift j')⁻¹) * (u.lift k * (u.lift k')⁻¹) =
        ((i : G)*(i' : G)⁻¹)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv',← mul_assoc]
      exact e
    rw [eq_comm,← inv_inv (s.lift j' * (s.lift j)⁻¹),inv_smul_eq_iff,← mul_smul,
      mul_inv_rev,inv_inv,w,eq_comm,inv_smul_eq_iff,h₀]
  have f := both (u.step k k') (h.symm ▸ s.step j' j)
  have v := u.unique k k' f
  have w := s.unique j' j (h.symm.trans f)
  subst k' j'
  simp only [mul_inv_cancel,mul_one] at e
  exact ⟨Subtype.ext (mul_inv_eq_one.mp e),rfl,rfl⟩

lemma sections_packed (h : ω ∈ C) (s : SectionAt G ω (other ω C)) (u : SectionAt G ω C) :
    Packed G ↥(stabilizer G ω) ↥(other ω C) ↥C := by
  classical
  have reach (t : Ω) : ∃ g : G, g • ω = t := by
    by_cases d : t ∈ C
    · exact ⟨_,u.hit ⟨t,d⟩⟩
    exact ⟨_,s.hit ⟨t,mem_insert_of_mem (mem_compl.mpr d)⟩⟩
  let p (g : G) := g • ω
  have sz (t : Ω) (_ : t ∈ univ) :
      (univ.filter fun g => p g = t).card = card ↥(stabilizer G ω) := by
    obtain ⟨g,hg⟩ := reach t
    let f (v : stabilizer G ω) := g*(v : G)
    have f₁ : Function.Injective f := fun _ _ e => Subtype.ext (mul_left_cancel e)
    rw [← card_univ,← card_image_of_injective _ f₁]
    congr 1
    ext v
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,e⟩
      have z : (g⁻¹*v) • ω = ω := by
        rw [mul_smul,inv_smul_eq_iff, hg]
        exact e
      exact ⟨⟨_,mem_stabilizer_iff.mpr z⟩,mem_univ _,mul_inv_cancel_left _ _⟩
    rintro ⟨l,_,rfl⟩
    exact ⟨mem_univ _,by unfold p f;rw [mul_smul,mem_stabilizer_iff.mp l.property,hg]⟩
  have e := card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  rw [sum_const_nat sz,card_univ,card_univ] at e
  unfold Packed
  rw [e,Fintype.card_coe,Fintype.card_coe,other_size h]
  linarith only [congrArg (fun t => t * card ↥(stabilizer G ω))
    (Nat.sub_add_cancel (card_le_univ C))]

end FlagPacking
