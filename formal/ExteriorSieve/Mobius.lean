import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
namespace ExteriorSieve
open Finset Function
open scoped Classical

variable {ι : Type} {s t : Finset ι} {f : Finset ι → ℝ} {i : ι}

def delta (f : Finset ι → ℝ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^(s.card - t.card) * f t

lemma delta_add (hi : i ∉ s) :
    delta f (insert i s) = delta (fun t => f (insert i t) - f t) s := by
  rw [delta,sum_powerset_insert hi,card_insert_of_notMem hi,←sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have lt := card_le_card (mem_powerset.mp ht)
  have hit := notMem_mono (mem_powerset.mp ht) hi
  rw [card_insert_of_notMem hit,show s.card+1-t.card=s.card-t.card+1 by omega,
    Nat.add_sub_add_right,pow_succ]
  ring

lemma inversion (f : Finset ι → ℝ) (s : Finset ι) :
    (∑ t ∈ s.powerset, delta f t) = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [delta]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,ih]
    have e : ∑ t ∈ s.powerset, delta f (insert i t) = f (insert i s) - f s := by
      refine (sum_congr rfl ?_).trans (ih fun t => f (insert i t) - f t)
      intro t ht
      exact delta_add (notMem_mono (mem_powerset.mp ht) hi)
    rw [e]
    ring

lemma delta_bound (hf : ∀ t, |f t| ≤ 1) (s : Finset ι) :
    |delta f s| ≤ (2:ℝ)^s.card := by
  unfold delta
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ s.powerset, (1:ℝ) :=
      sum_le_sum fun t _ => by simpa [abs_mul,abs_pow] using hf t
    _ = _ := by simp [card_powerset]

lemma charges (s : Finset ι) :
    (∑ t ∈ s.powerset, (2:ℝ)^t.card) = 3^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,card_insert_of_notMem hi,ih]
    have h : ∑ t ∈ s.powerset,(2:ℝ)^(insert i t).card =
        ∑ t ∈ s.powerset,(2:ℝ)^t.card*2 := by
      apply sum_congr rfl
      intro t ht
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hi),pow_succ]
    rw [h,←sum_mul,ih,pow_succ]
    ring

variable {G : Finset ι → Prop}

def stop (G : Finset ι → Prop) (f : Finset ι → ℝ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, if G t then delta f t else 0

lemma stop_exact (hs : ∀ t ⊆ s, G t) :
    stop G f s = f s := by
  unfold stop
  refine (sum_congr rfl ?_).trans (inversion _ _)
  exact fun t ht => if_pos (hs t (mem_powerset.mp ht))

lemma first_exit (h : ¬G s) (ht : G t) (hst : t ⊆ s) :
    ∃ u, t ⊆ u ∧ u ⊆ s ∧ G u ∧ ∃ a ∈ s, ¬ G (insert a u) := by
  let R := s.powerset.filter fun u => t ⊆ u ∧ G u
  obtain ⟨u,hu,hm⟩ := R.exists_max_image card
    ⟨t, mem_filter.mpr ⟨mem_powerset.mpr hst,Subset.refl _, ht⟩⟩
  obtain ⟨us,tu,gu⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp us
  refine ⟨u,tu,sub,gu,?_⟩
  by_contra! he
  have eq : s ⊆ u := by
    intro i hi
    by_contra hn
    have e := hm (insert i u) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hi sub),tu.trans (subset_insert _ _),he i hi⟩)
    rw [card_insert_of_notMem hn] at e
    omega
  exact h ((Subset.antisymm eq sub).symm ▸ gu)

end ExteriorSieve
end
