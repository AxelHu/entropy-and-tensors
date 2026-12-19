import BinaryHyperplanes.Syndrome
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-! Weight obstruction for a given second moment matrix and distinctness
of the simplex witness when its generating columns are independent. -/

noncomputable section
open Finset Matrix Function

namespace BinaryHyperplanes.Syndrome

/-- With zero first moment the Gram matrix factors through all
but one of the support rows. The positive-even rank and even
support-size constraints account for the exact two-point overhead. -/
theorem even_weight_lower {O I : Type*} [Fintype I] [DecidableEq O] [DecidableEq I]
    (rows : O→I→K) (S : Finset O)
    (first : ∀ i, ∑ x∈S, rows x i=0) (se : Even S.card)
    (C : Matrix I I K) (rpos : 0<C.rank) (re : Even C.rank)
    (gram : ∀ i j, C i j=∑ x∈S, rows x i*rows x j) : C.rank+2≤S.card := by
  classical
  have sm : S.Nonempty := by
    by_contra n
    have z : S=∅ := not_nonempty_iff_eq_empty.mp n
    have cz : C=0 := by ext i j; simp [gram,z]
    rw [cz,Matrix.rank_zero] at rpos
    omega
  obtain ⟨x,hx⟩ := sm
  let U := S.erase x
  let A : Matrix I U K := fun i y => rows y.val i
  let B : Matrix U U K := 1 + Matrix.of (fun _ _ => 1)
  have f (i : I) : ∑ y : U,A i y = rows x i := by
    have h := add_sum_erase S (fun y => rows y i) hx
    rw [first] at h
    have hh := congrArg (rows x i + ·) h
    have q : (∑ y : U,A i y)=∑ y∈S.erase x,rows y i := by
      rw [←Finset.attach_eq_univ]
      exact Finset.sum_attach U (fun y => rows y i)
    rw [q]
    simpa only [←add_assoc,twice,zero_add,add_zero] using hh
  have AB (i : I) (y : U) : (A*B) i y=A i y+rows x i := by
    unfold B
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,Matrix.mul_apply]
    simp only [Matrix.of_apply,mul_one,f]
  have id : C=A*B*Aᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [AB,transpose_apply,add_mul,sum_add_distrib,←mul_sum,f]
    have q : (∑ y : U,A i y*A j y)=∑ y∈S.erase x,rows y i*rows y j := by
      rw [←Finset.attach_eq_univ]
      exact Finset.sum_attach U (fun y => rows y i*rows y j)
    rw [q,add_comm]
    exact (gram i j).trans (add_sum_erase S (fun y => rows y i*rows y j) hx).symm
  have le : C.rank≤U.card := by
    rw [id]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (by simpa only [Fintype.card_coe] using A.rank_le_card_width))
  have eq : U.card+1=S.card := card_erase_add_one hx
  obtain ⟨q,hq⟩ := re
  obtain ⟨m,hm⟩ := se
  omega

/-- The simplex of §5 consists of distinct points whenever the
directions are independent and there are at least two of them. -/
theorem simplex_injective {J X : Type*} [Fintype J] [Nontrivial J]
    (p : X→K) (v : J→X→K) (hv : LinearIndependent K v) :
    Injective (simplexPoint p v) := by
  classical
  have ne (j : J) : ∑ i,v i ≠ v j := by
    intro h
    let c (i : J) : K := if i=j then 0 else 1
    have zero : ∑ i,c i • v i=0 := by
      have h' := sum_erase_add univ v (mem_univ j)
      rw [h] at h'
      have e : (∑ i∈univ.erase j,v i)=0 := add_right_cancel (h'.trans (zero_add _).symm)
      have q : (∑ i : J,c i • v i)=(∑ i∈univ.erase j,v i) := by
        rw [←sum_erase_add _ _ (mem_univ j)]
        have f : c j • v j=(0:X→K) := by simp [c]
        rw [f,add_zero]
        exact sum_congr rfl (fun i hi => by simp only [c,if_neg (mem_erase.mp hi).1,one_smul])
      exact q.trans e
    obtain ⟨k,hk⟩ := exists_ne j
    have lin := (linearIndependent_iff'.mp hv) univ c zero k (mem_univ k)
    simp [c,hk] at lin
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      cases j <;>
        have e := congrArg Prod.snd h <;>
        exact (one_ne_zero e).elim
  | some i =>
    cases j with
    | none =>
      cases i <;>
        have e := congrArg Prod.snd h <;>
        exact (one_ne_zero e.symm).elim
    | some j =>
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some j =>
          have e := congrArg Prod.fst h
          exact (ne j (add_left_cancel e)).elim
      | some i =>
        cases j with
        | none =>
          have e := congrArg Prod.fst h
          exact (ne i (add_left_cancel e.symm)).elim
        | some j =>
          have e := congrArg Prod.fst h
          have ij : i=j := hv.injective (add_left_cancel e)
          rw [ij]

end BinaryHyperplanes.Syndrome
