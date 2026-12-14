import OddCyclic.Edges

/-! # Ingleton for odd abelian-by-cyclic groups -/
namespace OddCyclic
open ClassThree
variable {G : Type*} [Group G] [Finite G]

theorem ingleton (N : Subgroup G) [N.Normal] [IsMulCommutative N] [IsCyclic (G ⧸ N)]
    (odd : Odd (Nat.card G)) (A B C D : Subgroup G) : Ing A B C D := by
  letI : CommGroup (G ⧸ N) := IsCyclic.commGroup
  letI : IsMulCommutative (G ⧸ N) := ⟨⟨fun x y => mul_comm x y⟩⟩
  have h := upstairs (A := over N A) (B := over N B) (X := over N (A ⊓ B))
    (Y := over N (A ⊓ C)) (Z := over N (B ⊓ C)) (P := over N (A ⊓ D)) (Q := over N (B ⊓ D))
    (le_inf (over_le N inf_le_left) (over_le N inf_le_right))
    (over_le N inf_le_left) (over_le N inf_le_left)
    (over_le N inf_le_left) (over_le N inf_le_left)
  have a := third N A B C D
  have b := fourth N A B D
  have c := activeComparison N A B C D odd
  have d := downstairs (under N A) (under N B) (under N C) (under N D)
  unfold span at a b c
  unfold score at d
  rw [ing_iff]
  unfold score
  rw [parts N (A ⊓ B),parts N (A ⊓ C),parts N (A ⊓ D),parts N (B ⊓ C),parts N (B ⊓ D),
      parts N A,parts N B,parts N (C ⊓ D),parts N (A ⊓ B ⊓ C),parts N (A ⊓ B ⊓ D)]
  simp only [under_inf]
  linarith only [a,b,c,d,h]

end OddCyclic
