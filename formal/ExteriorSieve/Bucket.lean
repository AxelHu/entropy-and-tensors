import ExteriorSieve.Encoding

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι]

lemma scaled_union {I A : Type} [Finite I] [Finite A]
    (P : A → Prop) (Q : I → A → Prop) {L c : ℕ} (hc : 0 < c)
    (cov : ∀ a, P a → ∃ i, Q i a)
    (bound : ∀ i, Nat.card {a // Q i a} * c ≤ L) :
    Nat.card {a // P a} * c ≤ Nat.card I * L := by
  have h := cover (B := fun i => {a // Q i a}) P (fun _ a => a.val) (L / c)
    (fun i => (Nat.le_div_iff_mul_le hc).mpr (bound i)) (by
      intro a ha
      obtain ⟨i,h⟩ := cov a ha
      exact ⟨i, ⟨a,h⟩,rfl⟩)
  apply (Nat.mul_le_mul_right c h).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

lemma remove_cost {cnt q cap gain cost target : ℕ}
    (hq : 0 < q) (hc : cnt * q^gain ≤ cap * q^cost)
    (ht : target + cost ≤ gain) : cnt * q^target ≤ cap := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq cost)
  rw [mul_assoc,←pow_add]
  exact (Nat.mul_le_mul_left cnt (Nat.pow_le_pow_right hq ht)).trans hc

variable [FiniteDimensional K W] [Finite K] [Finite W] {n : ℕ}

def supports (F : ι → Bil K W) (x : Fin n → ι → W) :=
  ∀ i j, block F (x i) (x j) = 0

lemma bucket (P : (ι → Bil K W) → Prop) (A : (Fin n → ι → W) → Prop)
    {s u a g : ℕ}
    (hu : n+1 ≤ Nat.card K ^ u) (hr : ∀ F, P F → 2*s ≤ weight F)
    (hc : Nat.card {F // P F} ≤ Nat.card K ^ a)
    (hg : g + (a + (u+s)*s) ≤ s*n)
    (h : ∀ x, A x → ∃ F, P F ∧ supports F x) :
    Nat.card {x // A x} * Nat.card K ^ g ≤ Nat.card (Fin n → ι → W) := by
  let q := Nat.card K
  let r := Nat.card (Fin n → ι → W)
  have hq : q > 0 := Nat.card_pos
  have bnd (F : {F // P F}) :
      Nat.card {x : Fin n → ι → W // supports F.val x} * q ^ (s*n) ≤ r * q ^ ((u+s)*s) := by
    have hD : 2*s ≤ finrank K (block F.val).range := by rw [block_rank]; exact hr _ F.property
    apply (isotropic_count (block F.val) s hD n).trans
    rw [pow_mul q (u+s),pow_add q u]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hu) _)
  apply remove_cost hq _ hg
  have e := scaled_union A (fun F : {F // P F} => supports F.val)
    (pow_pos hq (s*n)) (by
      intro x hx
      obtain ⟨F,hp,hs⟩ := h x hx
      exact ⟨⟨F,hp⟩,hs⟩) bnd
  apply (e.trans (Nat.mul_le_mul_right _ hc)).trans
  change q ^ a * (r * q ^ ((u+s)*s)) ≤ r * q ^ (a + (u+s)*s)
  rw [pow_add, mul_left_comm]

end ExteriorSieve
end
