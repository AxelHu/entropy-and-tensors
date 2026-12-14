import LocalTriple.Realize
import Mathlib.GroupTheory.Nilpotent

/-! # Cyclic prime-power groups have a chain of subgroups -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

lemma chain_dvd [IsCyclic K] (Y Z : Subgroup K) (h : Nat.card Y ∣ Nat.card Z) : Y ≤ Z := by
  classical
  letI := Fintype.ofFinite K
  let T := {x : K // x ^ Nat.card Z = 1}
  have ht : Nat.card T ≤ Nat.card Z := by
    unfold T
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  let embed : Z → T := fun z =>
    ⟨z.val,by
      have h' := congrArg (fun t : Z => (t.val:K)) (pow_card_eq_one' (x:=z))
      exact h'⟩
  have inj : Function.Injective embed := fun _ _ e => Subtype.ext (congrArg (fun t : T => t.val) e)
  have onto := ((Nat.bijective_iff_injective_and_card embed).mpr
    ⟨inj,le_antisymm (Nat.card_le_card_of_injective embed inj) ht⟩).2
  intro y hy
  have e : y ^ Nat.card Y = 1 := by
    exact congrArg (fun t : Y => (t.val:K)) (pow_card_eq_one' (x:=(⟨y,hy⟩:Y)))
  obtain ⟨n,hn⟩ := h
  obtain ⟨z,hz⟩ := onto ⟨y,by rw [hn,pow_mul,e,one_pow]⟩
  exact (show z.val = y from congrArg (fun t : T => t.val) hz) ▸ z.property

lemma chain [IsCyclic K] (hp : IsPGroup p K) (Y Z : Subgroup K) : Y ≤ Z ∨ Z ≤ Y := by
  obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp (hp.to_subgroup Y)
  obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp (hp.to_subgroup Z)
  rcases le_total a b with h|h
  · exact .inl (chain_dvd _ _ (by rw [ha,hb];exact Nat.pow_dvd_pow p h))
  · exact .inr (chain_dvd _ _ (by rw [ha,hb];exact Nat.pow_dvd_pow p h))

lemma chain_inside (hp : IsPGroup p K) {M : Subgroup K} [IsCyclic M]
    {Y Z : Subgroup K} (h : Y ≤ M) (h' : Z ≤ M) : Y ≤ Z ∨ Z ≤ Y := by
  have e := chain (hp.to_subgroup M) (Y.subgroupOf M) (Z.subgroupOf M)
  rcases e with l|r
  · left
    have a := sub_le M l
    rwa [inf_eq_left.mpr h,inf_eq_left.mpr h'] at a
  · right
    have a := sub_le M r
    rwa [inf_eq_left.mpr h,inf_eq_left.mpr h'] at a

end LocalTriple
