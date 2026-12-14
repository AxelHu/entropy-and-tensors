import MatchTPP.Fibre
import MatchTPP.Bound
import Mathlib.Data.Finset.Max

/-! Exact product and central quotient versions of the TPP-to-matching reduction. -/
noncomputable section
namespace MatchTPP
open QuadraticTPP Subgroup DigitTPP
variable {G I J K : Type*} [Group G] [Finite G] [Finite I] [Finite J] [Finite K]

lemma largest {X Y : Type*} [Finite X] [Finite Y] [Nonempty Y] (f : X → Y) :
    ∃ y, Nat.card X ≤ Nat.card Y * Nat.card {x // f x = y} := by
  letI := Fintype.ofFinite Y
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (fun y => Nat.card {x // f x = y})
    Finset.univ_nonempty
  refine ⟨y,?_⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]
    using Finset.sum_le_sum hy

variable (s : Layer G)
variable {x : I → G} {y : J → G} {z : K → G} (h : UniqueTriple x y z)

include h in
theorem exact_fibre :
    ∃ (p : G) (S : Finset (G ⧸ center G))
        (r : {i : I × J × K // x i.1 * y i.2.1 * z i.2.2 = p} → ((S ⊕ S) ⊕ Empty) → ℕ)
        (c : {i : I × J × K // x i.1 * y i.2.1 * z i.2.2 = p} → ((S ⊕ S) ⊕ Empty) → Additive s.W),
      Nat.card I * Nat.card J * Nat.card K ≤ Nat.card G *
        Nat.card {i : I × J × K // x i.1 * y i.2.1 * z i.2.2 = p} ∧
      Fintype.card S = Group.rank (G ⧸ center G) ∧ Matching (dotN _ _) r c := by
  let f := fun i : I × J × K => x i.1 * y i.2.1 * z i.2.2
  obtain ⟨p,hp⟩ := largest f
  rw [Nat.card_prod,Nat.card_prod,← mul_assoc] at hp
  let d : {i // f i = p} ↪ I × J × K := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨S,r,c,hs,he⟩ := fibre s h d p (fun _ => 1) (fun i => by
      change f i.val = (1 : s.W).val * p
      rw [coe_one,one_mul];exact i.property)
    (fun _ _ => 0) (fun _ : Empty => 0) (by intro; simp)
  exact ⟨p,S,r,c,hp,hs,he⟩

include h in
theorem quotient_fibre :
    ∃ (p : G ⧸ s.W) (S : Finset (G ⧸ center G)) (A : Finset s.W)
        (r : {i : I × J × K // s.π (x i.1 * y i.2.1 * z i.2.2) = p} → ((S ⊕ S) ⊕ A) → ℕ)
        (c : {i : I × J × K // s.π (x i.1 * y i.2.1 * z i.2.2) = p} →
          ((S ⊕ S) ⊕ A) → Additive s.W),
      Nat.card I * Nat.card J * Nat.card K ≤ Nat.card (G ⧸ s.W) *
        Nat.card {i : I × J × K // s.π (x i.1 * y i.2.1 * z i.2.2) = p} ∧
      Fintype.card S = Group.rank (G ⧸ center G) ∧ Fintype.card A = Group.rank s.W ∧
      Matching (dotN _ _) r c := by
  let f := fun i : I × J × K => x i.1 * y i.2.1 * z i.2.2
  obtain ⟨q,hq⟩ := largest (s.π ∘ f)
  rw [Nat.card_prod,Nat.card_prod,← mul_assoc] at hq
  obtain ⟨p,rfl⟩ := QuotientGroup.mk'_surjective s.W q
  let d : {i // s.π (f i) = s.π p} ↪ I × J × K := ⟨Subtype.val,Subtype.val_injective⟩
  let w := fun i => (⟨f (d i) / p,QuotientGroup.eq_iff_div_mem.mp i.property⟩ : s.W)
  obtain ⟨A,ha,hgen⟩ := Group.rank_spec s.W
  choose m hm using fun i => powers A hgen (w i)
  obtain ⟨S,r,c,hs,he⟩ := fibre s h d p w (fun i => (div_mul_cancel (f (d i)) p).symm)
    m (fun j => Additive.ofMul j.val) (fun i => by
      rw [eval,← hm,ofMul_prod]; simp only [ofMul_pow])
  exact ⟨s.π p,S,A,r,c,hq,hs,(Fintype.card_coe _).trans ha,he⟩

include h in
theorem polynomial (p : ℕ) [Fact p.Prime] {A : Type*} [Fintype A] (g : A → Additive s.W)
    (a : A → ℕ) (order : ∀ j, (p^(a j)) • g j = 0)
    (gen : ∀ w, ∃ r : A → ℕ, ∑ t, r t • g t = w) :
    let D := ∑ j, (p ^ a j - 1)
    let n := 2 * Group.rank (G ⧸ center G)
    let T := Nat.card I * Nat.card J * Nat.card K
    T ≤ Nat.card G * (n+D).choose D ∧
    T ≤ Nat.card (G ⧸ s.W) * (n+Group.rank s.W+D).choose D := by
  constructor
  · obtain ⟨q,S,r,c,hq,hs,he⟩ := exact_fibre s h
    letI := Fintype.ofFinite {i : I × J × K // x i.1 * y i.2.1 * z i.2.2 = q}
    apply hq.trans
    apply Nat.mul_le_mul_left
    rw [Nat.card_eq_fintype_card]
    simpa only [Fintype.card_sum,Fintype.card_empty,add_zero,hs,two_mul]
      using matching_bound p g a order gen he
  · obtain ⟨q,S,B,r,c,hq,hs,hb,he⟩ := quotient_fibre s h
    letI := Fintype.ofFinite {i : I × J × K // s.π (x i.1 * y i.2.1 * z i.2.2) = q}
    apply hq.trans
    apply Nat.mul_le_mul_left
    rw [Nat.card_eq_fintype_card]
    simpa only [Fintype.card_sum,hs,hb,two_mul] using matching_bound p g a order gen he

end MatchTPP
