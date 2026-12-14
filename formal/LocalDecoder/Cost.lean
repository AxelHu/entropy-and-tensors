import LocalDecoder.Detection

/-! Each charged test on a staircase costs at least L digits. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

namespace Stair
variable {C : Code ι} {L : ℕ} (s : Stair C L)

theorem cost (hp : p.Prime) {K : Label p C} {I : Finset ι}
    (paid : ∀ i ∈ I, Charge p C K (s.test i) (s.price i)) :
    p^(L * I.card) ≤ Nat.card (Input p C ⧸ K) := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let rep (a : I → Cyc p L) (i : ι) : ℤ :=
    if hi : i ∈ I then (a ⟨i,hi⟩).val else 0
  let f (a : I → Cyc p L) := K.mkQ (project p C.N (rep a))
  have eq (a b : I → Cyc p L) (i : ι) (hi : i ∈ I) :
      dv p L ((rep a - rep b) i) ↔ a ⟨i,hi⟩ = b ⟨i,hi⟩ := by
    rw [←dv.cast,Pi.sub_apply,Int.cast_sub]
    simp [rep,hi,sub_eq_zero]
  have inj : Function.Injective f := by
    intro a b hab
    have h : project p C.N (rep a-rep b) ∈ K := by
      rw [map_sub]
      exact (Submodule.Quotient.eq K).mp hab
    have off (i : ι) (hi : i ∉ I) : (rep a-rep b) i = 0 := by simp [rep,hi]
    have nr (i : ι) (hi : i ∈ I) (z : dv p L ((rep a-rep b) i)) :
        (rep a-rep b) i = 0 := by simp [rep,hi,(eq a b i hi).mp z]
    have d := s.detect hp paid off nr h
    funext i; exact (eq a b i i.property).mp (d i i.property)
  haveI : Finite (Input p C ⧸ K) := Finite.of_surjective _ K.mkQ_surjective
  have z := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fun,Nat.card_zmod,←pow_mul,Nat.card_eq_fintype_card,Fintype.card_coe] at z
  exact z

open scoped Classical in
def bill (p : ℕ) (K : Label p C) : Finset ι :=
  univ.filter fun i => Charge p C K (s.test i) (s.price i)

@[simp] lemma on_bill {K : Label p C} (i : ι) :
    i ∈ s.bill p K ↔ Charge p C K (s.test i) (s.price i) := by simp [bill]

lemma bill_cost (hp : p.Prime) (K : Label p C) :
    p^(L * (s.bill p K).card) ≤ Nat.card (Input p C ⧸ K) :=
  s.cost hp fun i hi => (s.on_bill i).mp hi

end Stair

end
end LocalDecoder
