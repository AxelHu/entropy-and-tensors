import FlagPacking.Orbit

/-! Below twice the binomial threshold, the two smaller sets are still subgroups. -/
namespace FlagPacking
open NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}
variable [Nonempty I] [Nonempty J] [Nonempty K]

omit [Nonempty I] [Nonempty K] in
lemma lift (H : UniqueTriple x y z) (ht : Packed G I J K) (d : Normalized z) (k : K) :
    z k ∈ stab (bag x z 1) := by
  obtain ⟨l,hl⟩ := d
  rw [stab_bag,one_mul]
  simpa [hl] using anchor H ht l k

omit [Nonempty I] [Nonempty K] in
lemma divides (H : UniqueTriple x y z) (ht : Packed G I J K)
    (d : Normalized x) (e : Normalized z) : card K ∣ count (card I) (p x z) 0 := by
  let D := zone (card I) (p x z) 0
  let P := univ.filter fun i => (x i)⁻¹ ∈ D
  let f (v : I × K) := (x v.1)⁻¹ * (z v.2 * 1)
  have one : (1 : G) ∈ bag x z 1 := by
    obtain ⟨k,hk⟩ := e
    have y₀ := cell_in x z 1 k (d.self _)
    simpa [hk] using y₀
  have u : (P ×ˢ univ).image f = D := by
    ext g
    constructor
    · intro hg
      obtain ⟨⟨i,k⟩,hu,rfl⟩ := mem_image.mp hg
      have t := (in_zero H _).mp (mem_filter.mp (mem_product.mp hu).1).2
      apply (in_zero H _).mpr
      simpa [f] using (stab (bag x z 1)).mul_mem t (lift H ht e k)
    intro hg
    have t := (in_zero H _).mp hg
    have h : g ∈ bag x z 1 := by simpa using (t 1).mp one
    obtain ⟨i,k,hi⟩ := in_bag.mp h
    refine mem_image.mpr ⟨(i,k),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_univ _⟩,hi⟩
    apply (in_zero H _).mpr
    rw [← hi,mul_one] at t
    exact ((stab (bag x z 1)).mul_mem_cancel_right (lift H ht e k)).mp t
  change card K ∣ D.card
  rw [← u,card_image_of_injective _ (pairs H 1),card_product,card_univ]
  exact dvd_mul_left _ _

theorem near (H : UniqueTriple x y z) (ht : Packed G I J K)
    (d : Normalized x) (e : Normalized z)
    (h : card I < 2 * minimum (card J) (card K))
    (g : G) : g ∈ stab (bag x z 1) ↔ ∃ k, z k = g := by
  have l : count (card I) (p x z) 0 < 2*card K := by
    have p : 0 < width (card J) (card K) :=
      Nat.add_pos_right _ Fintype.card_pos
    have q := Nat.mul_lt_mul_of_pos_right h p
    rw [← ht.size,mul_assoc,size_minimum _ _ Fintype.card_pos,← mul_assoc] at q
    exact Nat.lt_of_mul_lt_mul_right ((orbit_bound H ht).trans_lt q)
  obtain ⟨v,hv⟩ := divides H ht d e
  have f : v ≤ 1 := by
    by_contra! bad
    have := Nat.mul_le_mul_left (card K) (show 2 ≤ v by omega)
    rw [Nat.mul_comm (card K) 2] at this
    omega
  have h₀ : univ.image z ⊆ zone (card I) (p x z) 0 := by
    intro w hw
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    exact (in_zero H _).mpr (lift H ht e k)
  have eq := eq_of_subset_of_card_le h₀ (by
    rw [card_image_of_injective _ (inj_z H),card_univ]
    change count _ _ _ ≤ _
    rw [hv]
    simpa only [mul_one] using Nat.mul_le_mul_left (card K) f)
  rw [← in_zero H,← eq]
  simp

end FlagPacking
