import ExteriorSieve.Cost

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {j n T : ℕ} {H : ι → Submodule K (Fin n → K)}

variable {r c g : ℕ} [Finite K]

lemma lines : Nat.card (Grass K (r+1) r) ≤ Nat.card K ^ (r+1) := by
  have choose (L : Grass K (r+1) r) : ∃ v : Fin (r+1) → K, K ∙ v = L.val := by
    have n : finrank K L.val = 1 := by
      have e := L.val.finrank_quotient_add_finrank
      rw [finrank_pi,Fintype.card_fin] at e
      have d := L.property
      unfold cod at d
      omega
    obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L.val)
      (fun b => by rw [b,finrank_bot] at n;omega)
    exact ⟨v,Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      ((finrank_span_singleton hz).trans n.symm)⟩
  choose f eq using choose
  have inj : Injective f := by intro a b h; exact Subtype.ext (by rw [←eq a,←eq b,h])
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ inj

variable [FiniteDimensional K W] [Finite W]

lemma aut_thick : Nat.card K ^ (finrank K W*(finrank K W+1)) ≤
    2 * (Nat.card K ^ (finrank K W+1) * Nat.card (W ≃ₗ[K] W)) := by
  have c := condition_full (K := K) (W := W) (j := 1) (u := 0) (n := finrank K W + 1)
    (by simp) (by omega)
  rw [pow_one, ←frame_card, Nat.card_fun, Nat.card_fun, Nat.card_fin,Nat.card_fin,
    pow_one,Module.natCard_eq_pow_finrank (K := K) (V := W),←pow_mul] at c
  exact c.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lines))

omit [Finite W] [FiniteDimensional K W] in
lemma grass_density (hc : n = r + c) :
    Nat.card (Grass K n r) ≤ 2 * Nat.card K ^ (r*c+1) := by
  let B := Fin r → K
  have b : finrank K B = r := by unfold B;rw [finrank_pi,Fintype.card_fin]
  haveI : Finite ((Fin n → K) →ₗ[K] B) := Module.finite_of_finite K
  have x : Nat.card (Full K n B) ≤ Nat.card ((Fin n → K) →ₗ[K] B) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [←frame_card, count_maps,b,finrank_pi,Fintype.card_fin] at x
  have y := aut_thick (K := K) (W := B)
  rw [b] at y
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos (α := K)) (r*(r+1)))
  apply (Nat.mul_le_mul_left _ y).trans
  calc
    _ = (2 * Nat.card K ^ (r+1)) * (Nat.card (Grass K n r) * Nat.card (B ≃ₗ[K] B)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ x
    _ = _ := by
      rw [mul_assoc,←pow_add,mul_assoc,←pow_add,hc]
      congr 2
      ring

end ExteriorSieve
end
