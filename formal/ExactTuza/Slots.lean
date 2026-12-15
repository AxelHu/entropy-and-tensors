import ExactTuza.Trace

/-! The numerical price of the trace dominates the true ground-set objective; all equality conditions are retained. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def slots (s : Sys ι V a b) := ∑ i ∈ s.I, (a- #(s.trace.B i))

lemma outer_sum (s : Sys ι V a b) (i : ι) :
    #(s.outer i) + #(s.trace.B i) = #(s.B i) := card_sdiff_add_card_inter _ _

lemma outer_room (hi : i ∈ s.I) : #(s.outer i) ≤ a- #(s.trace.B i) := by
  have hh := s.lim i hi
  have ht := s.outer_sum i
  omega

lemma slot_bound (s : Sys ι V a b) : #(s.I.biUnion s.outer) ≤ s.slots :=
  card_biUnion_le.trans (sum_le_sum fun _ hi => outer_room hi)

lemma slot_eq (s : Sys ι V a b) : #(s.I.biUnion s.outer) = s.slots ↔ s.separate := by
  have hu : (∑ i ∈ s.I, #(s.outer i)) ≤ s.slots :=
    sum_le_sum fun _ hi => outer_room hi
  constructor
  · intro he
    have hh := le_antisymm card_biUnion_le (hu.trans_eq he.symm)
    have hx := (sum_eq_sum_iff_of_le (fun _ hi => outer_room (s:=s) hi)).mp (hh.symm.trans he)
    refine ⟨fun i hi => ?_,union_tight hh⟩
    have h := hx i hi
    have ht := s.outer_sum i
    have hl := s.lim _ hi
    omega
  rintro ⟨hr,hs⟩
  rw [card_biUnion hs]
  refine sum_congr rfl fun i hi => ?_
  have h := hr _ hi
  have ht := s.outer_sum i
  omega

lemma trace_value (s : Sys ι V a b) (v : ℝ) :
    s.trace.capacity v = (↑(#s.Y):ℝ) + s.slots + v* #s.I := by
  change (#s.Y:ℝ) + (∑ i ∈ s.I, ((a:ℝ)- #(s.trace.B i)+v)) = _
  have hh : (s.slots:ℝ) = ∑ i ∈ s.I, ((a:ℝ)- #(s.trace.B i)) := by
    unfold slots
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i hi => Nat.cast_sub (s.trace.lim _ hi)
  rw [hh,sum_add_distrib,sum_const,nsmul_eq_mul]
  ring

lemma capacity_le (s : Sys ι V a b) (v : ℝ) : s.objective v ≤ s.trace.capacity v := by
  rw [objective,space_size,trace_value,Nat.cast_add]
  exact add_le_add (add_le_add le_rfl (by exact_mod_cast s.slot_bound)) le_rfl

lemma capacity_eq (s : Sys ι V a b) (v : ℝ) :
    s.objective v = s.trace.capacity v ↔ s.separate := by
  rw [objective,space_size,trace_value,Nat.cast_add,add_left_inj,add_right_inj,
    Nat.cast_inj,s.slot_eq]

end Sys

end ExactTuza
