import FactorialThreshold.Pressure

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

lemma selector (A B : Submodule K V) :
    ∃ P : V →ₗ[K] V, B ≤ P.ker ∧ P.range ≤ A ∧ ∀ x ∈ A, x - P x ∈ A ⊓ B := by
  let F := B.mkQ.comp A.subtype
  obtain ⟨g,hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective
    F.range_rangeRestrict
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨A.subtype.comp (G.comp B.mkQ),?_,?_,?_⟩
  · intro v hv
    change A.subtype (G (B.mkQ v)) = 0
    rw [show B.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hv,map_zero,map_zero]
  · rintro _ ⟨x,rfl⟩
    exact Submodule.coe_mem _
  intro x hx
  let y : A := ⟨x,hx⟩
  let z := F.rangeRestrict y
  have h0 : G (B.mkQ x) = g z := DFunLike.congr_fun hG z
  constructor
  · exact A.sub_mem hx (Submodule.coe_mem _)
  change x - A.subtype (G (B.mkQ x)) ∈ B
  rw [h0]
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change B.mkQ (x - A.subtype (g z)) = 0
  rw [map_sub,sub_eq_zero]
  exact (congrArg Subtype.val (DFunLike.congr_fun hg z)).symm

variable {ι : Type} [DecidableEq ι] {s : Finset ι}

def mass (H : ι → Submodule K V) (s : Finset ι) :=
  (∑ i ∈ s, finrank K (H i)) - finrank K (s.sup H : Submodule K V)

def loom (H : ι → Submodule K V) (s : Finset ι) :=
  s.sup (fun i => H i ⊓ (s.erase i).sup H)

variable [FiniteDimensional K V]

lemma rank_union (H : ι → Submodule K V) (s : Finset ι) :
    finrank K (s.sup H : Submodule K V) ≤ ∑ i ∈ s, finrank K (H i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sup_insert,sum_insert hi]
    have := Submodule.finrank_sup_add_finrank_inf_eq (H i) (s.sup H)
    omega

lemma loom_small (H : ι → Submodule K V) (s : Finset ι) :
    finrank K (loom H s : Submodule K V) ≤ s.card * mass H s := by
  unfold loom
  apply (rank_union _ _).trans
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  have h := Submodule.finrank_sup_add_finrank_inf_eq (H i) ((s.erase i).sup H)
  rw [←sup_insert,insert_erase hi] at h
  have e := rank_union H (s.erase i)
  have hsum := add_sum_erase s (fun j => finrank K (H j)) hi
  unfold mass
  dsimp only at hsum ⊢
  apply Nat.le_sub_of_add_le
  rw [← hsum,add_comm _ (finrank K (s.sup H : Submodule K V)),h]
  exact Nat.add_le_add_left e _

end NullWindow
end
