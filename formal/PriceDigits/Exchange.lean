import MatchTPP.Nil
import Mathlib.Data.Real.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Linarith

/-!
Exchange in a filtered list of p-digits. Inactive slots can be
replaced by strictly earlier slots, without decreasing price.
-/
noncomputable section
namespace PriceDigits
open Multiplicative

variable {E T W R : Type*} [LinearOrder T] [AddCommGroup W] [CommRing R]

def ahead (f : E → W) (key : E → T) (i : E) : AddSubgroup W :=
  AddSubgroup.closure {x | ∃ j, key i < key j ∧ f j = x}

def Active (f : E → W) (key : E → T) (i : E) : Prop :=
  f i ∉ ahead f key i

def inc (δ : Multiplicative W →* R) (x : W) := δ (ofAdd x) - 1

lemma exchange (f : E → W) (key : E → T) {i : E} (hi : ¬Active f key i)
    (δ : Multiplicative W →* R) (u : R) (hu : inc δ (f i) * u ≠ 0) :
    ∃ j, key i < key j ∧ inc δ (f j) * u ≠ 0 := by
  by_contra! h
  have H : f i ∈ ahead f key i := not_not.mp hi
  have fix : δ (ofAdd (f i)) * u = u := by
    generalize f i = z at H ⊢
    induction H using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j,lt,rfl⟩ := hx
      exact sub_eq_zero.mp (by simpa [inc,sub_mul] using h j lt)
    | zero => simp
    | add a b _ _ ha hb => rw [ofAdd_add,map_mul,mul_assoc,hb,ha]
    | neg x _ hx =>
      calc
        δ (ofAdd (-x)) * u = δ (ofAdd (-x)) * (δ (ofAdd x) * u) := by rw [hx]
        _ = u := by rw [← mul_assoc,← map_mul,← ofAdd_add,neg_add_cancel,ofAdd_zero,
          map_one,one_mul]
  exact hu (by rw [inc,sub_mul,fix,one_mul,sub_self])

variable [Fintype E]

def fuel (key : E → T) (i : E) : ℕ :=
  (Finset.univ.filter fun j => key i < key j).card

lemma earlier (key : E → T) {i j : E} (h : key i < key j) :
    fuel key j < fuel key i := by
  apply Finset.card_lt_card
  constructor
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans h (Finset.mem_filter.mp ht).2⟩
  · intro le
    have a := le (show j ∈ Finset.univ.filter (fun k => key i < key k) by simp [h])
    simp at a

lemma bill {D : Type*} [AddCommMonoid D] (w : E → D) [DecidableEq E] (s : Multiset E) :
    (s.map w).sum = ∑ i, s.count i • w i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.count_cons,add_smul,
      Finset.sum_add_distrib]
    simp [ite_smul,add_comm]

end PriceDigits
