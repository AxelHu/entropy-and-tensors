import BlockDescent.Split
import BlockDescent.ExactLabel

/-! The weighted tradeoff holds at all sufficiently large integral scales. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
universe u v
variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {p q : ℕ}
    (U : Submodule ℤ X) (V : Submodule ℤ Y)
    [Finite (X ⧸ U)] [Finite (Y ⧸ V)]

theorem lossless (hp : 0 < p) (hq : 0 < q) :
    ∃ b : ℕ, ∀ m ≥ b,
      ∃ (K : Submodule ℤ (Fin (p*q*m) → X)) (L : Submodule ℤ (Fin (p*q*m) → Y)),
        Fits U V K (q*q*m) ∧ Fits V U L (p*p*m) ∧
        Served.{u,v} U V K L ∧ Split.{u,v} U V K L := by
  haveI := coin_finite (show 0 < count U V from Nat.mul_pos Nat.card_pos Nat.card_pos)
  obtain ⟨b,f⟩ := exact_labels U V (Coin (count U V)) hp hq
  refine ⟨b,fun m hm => ?_⟩
  obtain ⟨K,L,fK,fL,h⟩ := f m hm
  haveI := fK.2.1
  haveI := fL.2.1
  exact ⟨K,L,fK,fL,serves h,(serves h).split⟩

theorem exact_balanced :
    ∃ b : ℕ, ∀ m ≥ b,
      ∃ (K : Submodule ℤ (Fin m → X)) (L : Submodule ℤ (Fin m → Y)),
        Fits U V K m ∧ Fits V U L m ∧
        Served.{u,v} U V K L ∧ Split.{u,v} U V K L := by
  obtain ⟨b,h⟩ := lossless.{u,v} U V (p:=1) (q:=1) one_pos one_pos
  refine ⟨b,fun m hm => ?_⟩
  have f := h m hm
  rw [show 1*1*m = m by ring] at f
  exact f

end
end BlockDescent
