import Mathlib.Data.Fintype.Sum
import CommutingGraph.Closure

/-! Bipartite probes expose the two scales without any graphon uniqueness theorem. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

def rectList (r s : ℕ) : Finset ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) :=
  Finset.univ.image fun a : Fin r × Fin s => (Sum.inl a.1,Sum.inr a.2)

lemma rect_mem {r s : ℕ} (i : Fin r) (j : Fin s) :
    (Sum.inl i,Sum.inr j) ∈ rectList r s :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

def rectTest (r s : ℕ) [NeZero r] [NeZero s] : Test where
  V := Fin r ⊕ Fin s
  decV := inferInstance
  finV := inferInstance
  E := rectList r s
  he := ⟨_,rect_mem 0 0⟩
  hs := by
    intro a ha
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp ha
    simp [rectList]
  hc := by
    rintro (i|j)
    · exact ⟨Sum.inr 0,by simp,Or.inl (rect_mem i 0)⟩
    exact ⟨Sum.inl 0,by simp,Or.inr (rect_mem 0 j)⟩

lemma rect_v (r s : ℕ) [NeZero r] [NeZero s] : (rectTest r s).v = r+s := by
  change Fintype.card (Fin r ⊕ Fin s) = r+s
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

lemma rect_e (r s : ℕ) [NeZero r] [NeZero s] : (rectTest r s).e = r*s := by
  change (rectList r s).card = r*s
  unfold rectList
  rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa using h

lemma density_count (T : Test) (A : FG) :
    A.profile T = ((Finset.univ.filter (holds (⊥ : Subgroup A.G) T.E)).card:ℝ) /
      ((Fintype.card A.G:ℝ)^T.v) := by
  rw [FG.profile,density,Fintype.expect_eq_sum_div_card,←Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card_fun,Nat.cast_pow]
  rfl

lemma rect_low (r s : ℕ) [NeZero r] [NeZero s] (A : FG) :
    1 / (Fintype.card A.G:ℝ)^r ≤ A.profile (rectTest r s) := by
  let S := Finset.univ.filter (holds (⊥ : Subgroup A.G) (rectList r s))
  let f (g : Fin s → A.G) : Fin r ⊕ Fin s → A.G := Sum.elim (fun _ => 1) g
  have hf (g : Fin s → A.G) : f g ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a ha => ?_⟩
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp ha
    simp [f]
  have hi : Function.Injective (fun g => (⟨f g,hf g⟩ : S)) := by
    intro g h he
    exact funext fun j => congrFun (congrArg Subtype.val he) (Sum.inr j)
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hc
  rw [density_count,rect_v,pow_add,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (Fintype.card A.G:ℝ)^s ≤ S.card
  exact_mod_cast hc

end CommutingGraph
