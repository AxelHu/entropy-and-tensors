import BlockDescent.Split

/-! Weighted block theorem and the balanced two-symbol estimate. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
universe u v
variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {p q : ℕ}
    (U : Submodule ℤ X) (V : Submodule ℤ Y)
    [Finite (X ⧸ U)] [Finite (Y ⧸ V)]

theorem weighted (hp : 0 < p) (hq : 0 < q) :
    ∃ c d : ℕ, ∀ n k l : ℕ, n * q ≤ k * p → n * p ≤ l * q →
      ∃ (K : Submodule ℤ (Fin n → X)) (L : Submodule ℤ (Fin n → Y)),
        Fits U V K (k+c) ∧ Fits V U L (l+d) ∧
        Served.{u,v} U V K L ∧ Split.{u,v} U V K L := by
  haveI := coin_finite (show 0 < count U V from Nat.mul_pos Nat.card_pos Nat.card_pos)
  obtain ⟨c,d,f⟩ := labels U V (Coin (count U V)) hp hq
  refine ⟨c,d,fun n k l hk hl => ?_⟩
  obtain ⟨K,L,fK,fL,h⟩ := f n k l hk hl
  haveI := fK.2.1
  haveI := fL.2.1
  exact ⟨K,L,fK,fL,serves h,(serves h).split⟩

theorem balanced :
    ∃ c d : ℕ, ∀ n : ℕ,
      ∃ (K : Submodule ℤ (Fin n → X)) (L : Submodule ℤ (Fin n → Y)),
        Fits U V K (n+c) ∧ Fits V U L (n+d) ∧
        Served.{u,v} U V K L ∧ Split.{u,v} U V K L := by
  obtain ⟨c,d,h⟩ := weighted.{u,v} U V (p:=1) (q:=1) one_pos one_pos
  exact ⟨c,d,fun n => h n n n le_rfl le_rfl⟩

end
end BlockDescent
