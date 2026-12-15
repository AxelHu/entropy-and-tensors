import FactorialThreshold.PairDescent

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable [Finite K] {N y : ℕ}

def Increment (F : Finset (Alt K V 2)) (a y d : ℕ) :=
  ∀ A : Submodule K V, 0 < cod A → cod A ≤ 3*y →
  ∀ u : ℕ, ∀ E ⊆ F, (∀ f ∈ E, cod (A ⊓ rad f) ≤ cod A + u) →
    E.card ≤ Nat.card K ^ ((2*a+128*y)*u + 16*y*d)

lemma incremental (hc : Cap L (2*a)) (hF : ∀ f ∈ F, f ∈ L)
    (hd : ∀ f ∈ F, arank f = d) (hp : 0 < d) (hdy : d ≤ y)
    (hm : finrank K L ≤ a*y) (ih : Smaller L a y) :
    Increment F a y d := by
  intro A ha hb u E he h
  apply (Nat.le_mul_of_pos_left E.card (show 0 < 2 by omega)).trans
  apply step_count hc (fun f hf => hF _ (he hf)) (fun f hf => hd _ (he hf))
    hp hdy hm ih ha hb
  intro J hj f hf
  have h1 := fee_fresh hj f
  have h2 := h f hf
  have h3 : fee J f + arank (restrict2 J f) ≤ u := by omega
  nlinarith only [Nat.mul_le_mul_left (2*a) h3,Nat.mul_le_mul_left (128*y)
    (show arank (restrict2 J f) ≤ u by omega),Nat.zero_le (a*arank (restrict2 J f))]

lemma dense_case (hc : Cap L (2*a)) (hF : ∀ f ∈ F, f ∈ L)
    (hd : ∀ f ∈ F, arank f = d) (hp : 0 < d) (hdy : d ≤ y)
    (hm : finrank K L ≤ a*y) (ih : Smaller L a y)
    (hb : cod A ≤ 3*y) (h : F.card > 2*(F.filter
      (fun f => cod (rad f ⊔ A) ≤ d/8)).card) :
    F.card ≤ Nat.card K ^ ((a+128*y)*d) := by
  let E := F.filter (fun f => ¬cod (rad f ⊔ A) ≤ d/8)
  have he : E ⊆ F := filter_subset ..
  have hv : F.card ≤ 2*E.card := by
    have := card_filter_add_card_filter_not (s := F) (fun f => cod (rad f ⊔ A) ≤ d/8)
    unfold E
    omega
  rcases E.eq_empty_or_nonempty with h0|⟨g,hg⟩
  · rw [h0,card_empty,mul_zero] at hv
    omega
  have ha : 0 < cod A :=
    lt_of_le_of_lt (Nat.zero_le _) ((lt_of_not_ge (mem_filter.mp hg).2).trans_le
      (cod_antitone le_sup_right))
  apply hv.trans
  apply step_count hc (fun f hf => hF _ (he hf)) (fun f hf => hd _ (he hf))
    hp hdy hm ih ha hb
  intro J hj f hf
  have h1 := fee_half J f
  have h2 := rank_drop J f
  rw [sup_comm] at h2
  have h3 := cod_antitone (sup_le_sup_left hj (rad f))
  have h4 := (mem_filter.mp hf).2
  have h5 := hd f (he hf)
  have h6 : 8*arank (restrict2 J f) + d ≤ 8*d := by omega
  nlinarith only [Nat.mul_le_mul_left a (h1.trans h5.le),Nat.mul_le_mul_left (16*y) h6]

omit [Finite K] [FiniteDimensional K V] in
lemma choose_steps (hd : 0 < d) (hdy : d ≤ y) :
    ∃ N, 0 < N ∧ 2*y ≤ N*d ∧ N*d ≤ 3*y := by
  refine ⟨(2*y)/d+1,Nat.succ_pos _,?_,?_⟩ <;>
    rw [add_mul,one_mul] <;>
    have h := Nat.div_add_mod (2*y) d <;>
    rw [mul_comm d _] at h <;>
    have := Nat.mod_lt (2*y) hd <;>
    omega


end FactorialThreshold
end
