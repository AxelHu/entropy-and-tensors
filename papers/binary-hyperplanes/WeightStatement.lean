import BinaryHyperplanes

open Finset Module
open scoped Matrix

namespace BinaryHyperplanes.WeightStatement

theorem determinantSyndrome {W I : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Fintype (Dual K W)] [Fintype I] [DecidableEq I]
    (w : I→I→W) (sym : ∀ i j,w i j=w j i)
    (dim : finrank K W=Fintype.card I+1) (z : Dual K W) (q : W) (qz : z q=1)
    (diag : ∀ i,z (w i i)=0)
    (uniq : ∀ c : Dual K W,(∀ i,c (w i i)=0) → c=0 ∨ c=z)
    (onto : ∀ a : I→K,∃ c : Dual K W,∀ i,c (w i i)=a i) :
    (∑ c : Dual K W,(pencil w c).det)=0 ∧
    (∀ i j, (∑ c : Dual K W,(pencil w c).det*c (w i i)*c (w j j))=z (w i j)) ∧
    (∑ c : Dual K W,c q*(pencil w c).det)=1 := by
  have nz : z≠0 := fun h => by simp [h] at qz
  exact ⟨DeterminantSyndrome.determinant_even w dim,
    DeterminantSyndrome.determinant_second_moment sym dim z nz diag uniq onto,
    DeterminantSyndrome.determinant_transverse_from_coordinates sym dim z q qz diag uniq onto⟩

theorem weightLower {O I : Type*} [Fintype I] [DecidableEq O] [DecidableEq I]
    (rows : O→I→K) (S : Finset O)
    (first : ∀ i, ∑ x∈S, rows x i=0) (se : Even S.card)
    (C : Matrix I I K) (rpos : 0<C.rank) (re : Even C.rank)
    (gram : ∀ i j, C i j=∑ x∈S, rows x i*rows x j) : C.rank+2≤S.card :=
  Syndrome.even_weight_lower rows S first se C rpos re gram

end BinaryHyperplanes.WeightStatement
