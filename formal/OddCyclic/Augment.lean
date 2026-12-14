import OddCyclic.Span

/-! # Augmentation spans and their cardinality -/
namespace OddCyclic
open AddSubgroup
variable {L R : Type*} [CommGroup L] [CommRing R] (T : L →* R)

def aug (P : Subgroup L) : AddSubgroup R :=
  closure ((fun s => T s - 1) '' (P:Set L))

lemma diff_mem {P : Subgroup L} {s : L} (h : s ∈ P) : T s - 1 ∈ aug T P :=
  subset_closure ⟨s,h,rfl⟩

lemma aug_closed (P : Subgroup L) : Closed (aug T P) := by
  intro x hx y hy
  induction hx,hy using closure_induction₂ with
  | mem x y hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    rw [show (T a-1)*(T b-1) = (T (a*b)-1) - (T a-1) - (T b-1) by rw [map_mul];ring]
    exact (aug T P).sub_mem ((aug T P).sub_mem (diff_mem T (P.mul_mem ha hb))
      (diff_mem T ha)) (diff_mem T hb)
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact (aug T P).add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact (aug T P).add_mem h k
  | neg_left _ _ _ _ h => rw [neg_mul]; exact (aug T P).neg_mem h
  | neg_right _ _ _ _ h => rw [mul_neg]; exact (aug T P).neg_mem h

lemma aug_le {P : Subgroup L} {K : AddSubgroup R}
    (h : ∀ s ∈ P, T s - 1 ∈ K) : aug T P ≤ K := by
  apply (closure_le K).mpr
  rintro _ ⟨s,hs,rfl⟩
  exact h s hs

theorem aug_card [Finite L] [Finite R] (P Q : Subgroup L)
    (top : P ⊔ Q = ⊤) (odd : Odd (Nat.card L))
    (two : Function.Injective (fun r : R => 2*r)) :
    Nat.card (Set.range T) ≤ Nat.card (aug T P ⊔ aug T Q : AddSubgroup R) := by
  apply unitSpan _ _ (aug_closed T P) (aug_closed T Q) _ _ odd _ two
  · rintro _ ⟨s,rfl⟩
    obtain ⟨p,hp,q,hq,rfl⟩ := Subgroup.mem_sup.mp
      (show s ∈ P ⊔ Q by rw [top]; trivial)
    exact ⟨T p,T q,diff_mem T hp,diff_mem T hq,(map_mul T p q).symm⟩
  · rintro _ ⟨s,rfl⟩
    rw [←map_pow,pow_card_eq_one',map_one]

end OddCyclic
