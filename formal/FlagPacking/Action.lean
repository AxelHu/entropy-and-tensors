import FlagPacking.Flags
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-! The regular-flag hypothesis is invariant under complementation with the mark kept. -/
namespace FlagPacking
open DigitTPP Finset MulAction
open Fintype (card)
open scoped Pointwise
variable {G Ω : Type*} [Group G] [Fintype G] [DecidableEq Ω] [Fintype Ω]
  [MulAction G Ω] {ω : Ω} {C : Finset Ω}

structure Regular (G : Type*) [Group G] [MulAction G Ω] (ω : Ω) (C : Finset Ω) : Prop where
  mark : ω ∈ C
  sharp : ∀ t (D : Finset Ω), t ∈ D → D.card = C.card →
    ∃! g : G, g • ω = t ∧ g • C = D

def other (ω : Ω) (C : Finset Ω) : Finset Ω := insert ω Cᶜ

lemma other_size (h : ω ∈ C) : (other ω C).card = card Ω - C.card + 1 := by
  rw [other,card_insert_of_notMem (by simpa using h),card_compl]

lemma both {t : Ω} (h : t ∈ C) (u : t ∈ other ω C) : t = ω := by
  rcases mem_insert.mp u with e|f
  · exact e
  exact False.elim (mem_compl.mp f h)

lemma other_other (h : ω ∈ C) : other ω (other ω C) = C := by
  ext t
  by_cases e : t = ω
  · simp [other,e,h]
  simp [other,e]

omit [Fintype G] [Fintype Ω] in
lemma acted_size (g : G) (D : Finset Ω) : (g • D).card = D.card :=
  card_image_of_injective _ (MulAction.injective g)

omit [Fintype G] [Fintype Ω] in
lemma acted_mem (g : G) (D : Finset Ω) (v : Ω) : v ∈ g • D ↔ g⁻¹ • v ∈ D := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_smul_finset.mp h
    rwa [inv_smul_smul]
  intro h
  exact mem_smul_finset.mpr ⟨_,h,smul_inv_smul _ _⟩

omit [Fintype G] in
lemma acted_other (g : G) : g • other ω C = other (g • ω) (g • C) := by
  ext t
  simp only [acted_mem,other,mem_insert,mem_compl,inv_smul_eq_iff]

omit [Fintype G] in
lemma Regular.other (r : Regular G ω C) : Regular G ω (FlagPacking.other ω C) := by
  refine ⟨mem_insert_self _ _,?_⟩
  intro t D ht hD
  have f : (FlagPacking.other t D).card = C.card := by
    rw [other_size ht]
    rw [other_size r.mark] at hD
    have s := card_le_univ C
    have u := card_pos.mpr ⟨ω,r.mark⟩
    omega
  obtain ⟨g,⟨h₁,h₂⟩,uniq⟩ := r.sharp t (FlagPacking.other t D) (mem_insert_self _ _) f
  refine ⟨g,⟨h₁,by rw [acted_other,h₁,h₂,other_other ht]⟩,?_⟩
  rintro h ⟨u,v⟩
  apply uniq
  refine ⟨u,?_⟩
  rw [← other_other r.mark,acted_other,u,v]

omit [Fintype G] [Fintype Ω] in
lemma Regular.free (r : Regular G ω C) {g : G} (h : g • ω = ω) (k : g • C = C) :
    g = 1 := (r.sharp _ _ r.mark rfl).unique ⟨h,k⟩ ⟨one_smul _ _,one_smul _ _⟩

omit [Fintype G] in
lemma Regular.triple (r : Regular G ω C) :
    UniqueTriple (fun s : stabilizer G ω => (s : G))
      (fun t : stabilizer G (FlagPacking.other ω C) => (t : G))
      (fun u : stabilizer G C => (u : G)) := by
  intro s s' t t' u u' e
  let S : G := ↑(s*s'⁻¹)
  let T : G := ↑(t*t'⁻¹)
  let U : G := ↑(u*u'⁻¹)
  have f : S*T*U = 1 := e
  have hs : S • ω = ω := mem_stabilizer_iff.mp (s*s'⁻¹).property
  have ht : T • FlagPacking.other ω C = FlagPacking.other ω C :=
    mem_stabilizer_iff.mp (t*t'⁻¹).property
  have hu : U • C = C := mem_stabilizer_iff.mp (u*u'⁻¹).property
  have rel : T • (U • ω) = ω := by
    have g : T*U = S⁻¹ := by rw [← mul_eq_one_iff_eq_inv',← mul_assoc,f]
    rw [← mul_smul,g,inv_smul_eq_iff]
    exact hs.symm
  have eu : U • ω = ω := by
    apply both (C := C)
    · exact hu ▸ smul_mem_smul_finset (a := U) r.mark
    have f' : T • (U • ω) ∈ T • FlagPacking.other ω C := by
      rw [rel,ht]
      exact mem_insert_self _ _
    rwa [acted_mem,inv_smul_smul] at f'
  have vu := r.free eu hu
  rw [eu] at rel
  have vt := r.other.free rel ht
  have vs : S = 1 := by simpa [vu,vt] using f
  exact ⟨mul_inv_eq_one.mp (Subtype.ext vs),mul_inv_eq_one.mp (Subtype.ext vt),
    mul_inv_eq_one.mp (Subtype.ext vu)⟩

end FlagPacking
