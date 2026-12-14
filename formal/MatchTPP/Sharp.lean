import MatchTPP.Coordinates
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! One coordinate set shared by all cyclic factors: no loss in the leading term. -/
noncomputable section
namespace MatchTPP
open Finset
variable {W I J κ : Type*} [AddCommGroup W] [Fintype I] [Fintype J] [Fintype κ]

def FreeSum (g : I → W) : Prop := ∀ s : Finset I, ∑ t ∈ s, g t = 0 → s = ∅

theorem repeat_free (g : J → W) (m : J → ℕ)
    (box : ∀ r : J → ℕ, (∀ j, r j ≤ m j) → ∑ t, r t • g t = 0 → ∀ j,r j = 0) :
    FreeSum (fun i : (j : J) × Fin (m j) => g i.1) := by
  classical
  intro s h
  let a := fun j => s.filter (fun i => i.1 = j)
  have e : ∑ j, (a j).card • g j = 0 := by
    rw [← s.sum_fiberwise (fun i => i.1) (fun i => g i.1)] at h
    refine Eq.trans (sum_congr rfl ?_) h
    intro j _
    rw [← sum_const]
    exact sum_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2.symm
  have b (j : J) : (a j).card ≤ m j := by
    have le : a j ⊆ univ.image (fun t : Fin (m j) => (⟨j,t⟩ : (x : J) × Fin (m x))) := by
      rintro ⟨x,t⟩ hx
      have hxj : x = j := (mem_filter.mp hx).2
      subst x
      exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
    exact (card_le_card le).trans (card_image_le.trans (by simp))
  have z := box _ b e
  apply eq_empty_of_forall_notMem
  intro i hi
  have pos : 0 < (a i.1).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  exact pos.ne' (z _)

variable [DecidableEq κ]
def sets (κ : Type*) [Fintype κ] (d : ℕ) := (univ : Finset κ).powersetCard d

omit [DecidableEq κ] in
lemma set_size (d : ℕ) : Fintype.card (sets κ d) = (Fintype.card κ).choose d := by
  rw [Fintype.card_coe,sets,card_powersetCard,card_univ]

def label (S : sets κ (Fintype.card I)) : I ≃ S.val :=
  Fintype.equivOfCardEq ((Fintype.card_coe _).trans (mem_powersetCard.mp S.property).2).symm

def row (S : sets κ (Fintype.card I)) (t : κ) : ℕ := if t ∈ S.val then 1 else 0
def col (g : I → W) (T : sets κ (Fintype.card I)) (t : κ) : W :=
  ∑ j, if t = (label T j).val then g j else 0

theorem missing (g : I → W) (S T : sets κ (Fintype.card I)) :
    dotN κ W (row T) (col g T) - dotN κ W (row S) (col g T) =
    ∑ j ∈ univ.filter (fun j : I => (label T j).val ∉ S.val), g j := by
  have e (U : sets κ (Fintype.card I)) :
      dotN κ W (row U) (col g T) = ∑ j : I, if (label T j).val ∈ U.val then g j else 0 := by
    rw [eval]
    simp only [row,col,ite_smul,one_smul,zero_smul]
    rw [← sum_filter,sum_comm]
    simp
  rw [e,e,← sum_sub_distrib,sum_filter]
  apply sum_congr rfl
  intro j _
  simp [(label T j).property]
  split <;> simp_all

theorem sharp (g : I → W) (free : FreeSum g) :
    Matching (dotN κ W) (row (I:=I)) (col g) := by
  intro S T
  refine ⟨fun h => ?_,by rintro rfl; rfl⟩
  have he := free _ ((missing g S T).symm.trans (sub_eq_zero.mpr h.symm))
  have sub : T.val ⊆ S.val := by
    intro t ht
    obtain ⟨j,hj⟩ := (label T).surjective ⟨t,ht⟩
    by_contra hn
    have hm : j ∈ univ.filter (fun i : I => (label T i).val ∉ S.val) :=
      mem_filter.mpr ⟨mem_univ _,by simpa [hj] using hn⟩
    rw [he] at hm
    exact notMem_empty _ hm
  exact Subtype.ext (eq_of_subset_of_card_le sub
    (by rw [(mem_powersetCard.mp S.property).2,(mem_powersetCard.mp T.property).2])).symm

end MatchTPP
