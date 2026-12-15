import ExactTuza.Slots

/-! All systems within a linear window of optimality have the entire core structure; only the disjointness and size of the outside parts can still be lost. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

variable {v M : ℝ} {n : ℕ}

def Core (s : Sys ι V a b) (n : ℕ) :=
  1 ≤ n ∧ n ≤ a ∧ #s.Y = n+b ∧ s.trace.Complete

def Standard (s : Sys ι V a b) (n : ℕ) := s.Core n ∧ s.separate

lemma Core.rows (he : s.Core n) : #s.I = (n+b).choose b := by
  have hq : s.sides = s.Y.powersetCard b := he.2.2.2.1
  have hc := congrArg Finset.card hq
  rw [sides,card_image_of_injOn (fun _ hi _ hj eq => injective hi hj eq),card_powersetCard,
    he.2.2.1] at hc
  exact hc

lemma Core.size (he : s.Core n) (hi : i ∈ s.I) : #(s.trace.B i) = n := by
  have hq : s.trace.B i = s.Y \ s.Q i := he.2.2.2.2 i hi
  rw [hq,card_sdiff_of_subset (show s.Q i ⊆ s.Y from subset_biUnion_of_mem _ hi),he.2.2.1,s.width i hi]
  omega

lemma Core.cap (he : s.Core n) (v : ℝ) : s.trace.capacity v = price a b v n := by
  have hs : s.slots = #s.I*(a-n) := sum_const_nat (fun i hi => by rw [he.size hi])
  rw [trace_value,hs,he.rows,he.2.2.1,price,Nat.cast_mul,Nat.cast_sub he.2.1]
  push_cast
  ring

lemma core_of_complete (hl : s.trace.Long m) (hm : 0 < m)
    (hi : s.trace.I.Nonempty) (hc : s.trace.Complete) : ∃ n, s.Core n := by
  obtain ⟨i,hi⟩ := hi
  have he : s.trace.A i = s.Y := by
    change s.trace.B i ∪ s.Q i = s.Y
    rw [hc.2 i hi]
    exact sdiff_union_of_subset (subset_biUnion_of_mem _ hi)
  exact ⟨_,le_trans (by omega : 1 ≤ 16*m) (hl i hi),s.trace.lim _ hi,
    (congrArg Finset.card he.symm).trans (card_A hi),hc⟩

theorem near (s : Sys ι V a b) (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) (hc : Ceiling a b v M)
    (hn : (8:ℝ)*lossFactor b L*(M-s.objective v) ≤ m) :
    ∃ n, s.Core n ∧ s.trace.capacity v = price a b v n := by
  have he := s.trace.thin_kept h hv hc ((mul_le_mul_of_nonneg_left
    (sub_le_sub_left (s.capacity_le v) M) (by positivity)).trans hn)
  have hl := thin_long h he
  rw [kept_self hl] at he
  have hI := thin_nonempty h he
  have ht := rigid h.hb hl h.hm (thin_defects h he) hI (fun _ _ => inter_subset_right)
  obtain ⟨n,hc⟩ := core_of_complete hl h.mp hI ht
  exact ⟨n,hc,hc.cap v⟩

#print axioms near

end Sys

end ExactTuza
