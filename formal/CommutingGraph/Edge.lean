import CommutingGraph.Sweep
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Partial relaxation of edge constraints. A single change is a commutator defect. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

def weight (J N : Subgroup H) (E F : Finset (V × V)) (f : V → H) : ℝ :=
  if valid J N E F f then (size N)⁻¹ ^ F.card else 0

variable {N J : Subgroup H} {E F : Finset (V × V)} {f : V → H} {i j : V}

omit [Fintype H] in
lemma holds_insert : holds N (insert (i,j) E) f ↔ holds N E f ∧ ⁅f i,f j⁆ ∈ N := by
  simp only [holds,Finset.forall_mem_insert,and_comm]

lemma edge_diff (hf : ¬adj F i j) :
    weight J N (insert (i,j) E) F f - weight J N E (insert (i,j) F) f =
      if valid J N E F f then (size N)⁻¹ ^ F.card * errorAt N ⁅f i,f j⁆ else 0 := by
  have hn : (i,j) ∉ F := fun h => hf (Or.inl h)
  have h₁ : valid J N (insert (i,j) E) F f ↔ valid J N E F f ∧ ⁅f i,f j⁆ = 1 := by
    unfold valid
    rw [holds_insert,Subgroup.mem_bot];tauto
  have h₂ : valid J N E (insert (i,j) F) f ↔ valid J N E F f ∧ ⁅f i,f j⁆ ∈ N := by
    unfold valid
    rw [holds_insert];tauto
  simp only [weight,h₁,h₂,Finset.card_insert_of_notMem hn,pow_succ,errorAt]
  by_cases hv : valid J N E F f
  · simp [hv,mul_sub]
  simp [hv]

def fee (J N : Subgroup H) (E F : Finset (V × V)) (i j : V) (f : V → H) : ℝ :=
  𝔼 x, 𝔼 y, (weight J N (insert (i,j) E) F (sweep f i j x y) -
    weight J N E (insert (i,j) F) (sweep f i j x y))

lemma raw_filter (N A B : Subgroup H) (c : ℝ) :
    (𝔼 x : H, 𝔼 y : H, if x ∈ A ∧ y ∈ B then c * errorAt N ⁅x,y⁆ else 0) =
      c * raw N A B / size (⊤ : Subgroup H) / size (⊤ : Subgroup H) := by
  rw [size,cells_top,Finset.card_univ]
  simp only [Fintype.expect_eq_sum_div_card,div_eq_mul_inv,←Finset.sum_mul,ite_and,Finset.sum_ite_irrel,
    Finset.sum_const_zero,←Finset.sum_filter,raw,cells,errorRow,←Finset.mul_sum]

lemma fee_formula (h : stable J N) (hij : i ≠ j) (he : ¬adj E i j) (hf : ¬adj F i j) :
    fee J N E F i j f =
      if valid J N E F (sweep f i j 1 1) then (size N)⁻¹ ^ F.card *
        raw N (choices h E F f i) (choices h E F f j) / size (⊤ : Subgroup H) /
          size (⊤ : Subgroup H) else 0 := by
  unfold fee
  simp only [edge_diff hf,sweep_left hij,sweep_right]
  rw [←raw_filter]
  by_cases hv : valid J N E F (sweep f i j 1 1)
  · rw [if_pos hv]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
    rw [sweep_valid h hij he hf]
    simp only [hv,true_and]
  rw [if_neg hv]
  have hn (x y : H) : ¬valid J N E F (sweep f i j x y) :=
    fun hv' => hv ((sweep_valid h hij he hf).mp hv').1
  simp [hn]

end CommutingGraph
