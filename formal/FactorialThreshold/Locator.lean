import FactorialThreshold.Price

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

variable [Finite K] {u g b : ℕ}

lemma enc (hr : uniform s r) (hA : ∀ H ∈ s, A ≤ H) (hb : cod A ≤ r+b) :
    s.card ≤ Nat.card K ^ (b*r+r) := by
  have h1 := kernel_bound (A := A) (fun i : s => i.val) Subtype.val_injective
    (fun i => hA _ i.property) (fun i => hr _ i.property)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h1
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos : 0 < Nat.card K) (r*r))
  rw [←pow_add]
  exact h1.trans (Nat.pow_le_pow_right Nat.card_pos
    (by nlinarith only [Nat.mul_le_mul_right r hb]))

lemma sparse_enc (hs : ∀ H ∈ s, A ≤ H) (hg : ∀ H ∈ s, cod H ≤ g) (hu : cod A ≤ u) :
    s.card ≤ Nat.card K ^ (u*g+2*g) := by
  have hc : (s.image cod).card ≤ Nat.card K ^ g := by
    have hi : s.image cod ⊆ range (g+1) := by
      intro i hi
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (hg _ hU))
    have h1 := card_le_card hi
    rw [card_range] at h1
    exact h1.trans ((show g+1 ≤ 2^g from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left (two_field K) g))
  have h2 : s.card ≤ Nat.card K ^ (u*g+g) * (s.image cod).card := by
    apply card_le_mul_card_image
    intro d hd
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hd
    have hr : uniform (s.filter fun H => cod H = cod U) (cod U) :=
      fun _ h => (mem_filter.mp h).2
    apply (enc hr (A := A) (b := u) (fun _ h => hs _ (mem_filter.mp h).1) (by omega)).trans
    exact Nat.pow_le_pow_right Nat.card_pos
      (Nat.add_le_add (Nat.mul_le_mul_left _ (hg _ hU)) (hg _ hU))
  apply h2.trans
  rw [show u*g+2*g = u*g+g+g by omega,pow_add _ (u*g+g) g]
  exact Nat.mul_le_mul_left _ hc

lemma locator (hr : uniform s r) (R Z : Submodule K V) (hR : Z ≤ R)
    (hz : ∀ H ∈ s, Z ≤ H) (ha : ∀ H ∈ s, cod (R ⊓ H) ≤ cod R + g)
    (hu : cod Z ≤ cod R + u) (hb : cod R ≤ r+b) :
    s.card ≤ Nat.card K ^ ((b+g)*r+r+(u*g+2*g)) := by
  let proj : Submodule K V → Submodule K R := cut R
  have h1 : (s.image proj).card ≤ Nat.card K ^ (u*g+2*g) := by
    apply sparse_enc (A := cut R Z)
    · intro T hT
      obtain ⟨H,hH,rfl⟩ := mem_image.mp hT
      exact Submodule.comap_mono (hz _ hH)
    · intro T hT
      obtain ⟨H,hH,rfl⟩ := mem_image.mp hT
      have h1 := ha H hH
      have h2 := cut_dim R H
      have h3 := cod_lattice R H
      unfold proj
      omega
    · have := cod_restrict hR
      unfold cut
      omega
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ h1)
  apply card_le_mul_card_image
  intro T hT
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
  apply enc (r := r) (b := b+g) (A := R ⊓ U)
  · exact fun H h => hr H (mem_filter.mp h).1
  · intro H h
    have he : cut R H = cut R U := (mem_filter.mp h).2
    rw [←cut_sub R U,←he,cut_sub]
    exact inf_le_right
  · have := ha U hU
    omega


end FactorialThreshold
end
