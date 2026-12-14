import GuardedDuality.Timelines
import Mathlib.FieldTheory.Finite.GaloisField

/-! # All positive hypotheses reduced to the index vector of a finite group -/

namespace GuardedDuality.Channel
open scoped Classical
noncomputable section

namespace Source
variable {G : Type} [Group G] [Finite G] (b : Source G)

variable {K : Type} [Field K] [Fintype K]

def system (q : Fintype.card K = 128) : Panel (Option Point) Ticket b.Sample K where
  see := b.see
  tag := b.aid
  must t := t.ctx.image some
  can := Ticket.can
  apart := Ticket.apart
  len := b.len
  digits := b.word q
  slope := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_option,Ticket.count,q]; decide))
  move := b.shift q
  know t m h j _ := b.recover q t m h j

lemma finished (q : Fintype.card K = 128) (cap : b.H Finset.univ ≤ 2999800)
    (matchH : b.H = target 128) :
    (b.system q).Finished b.raw b.marks (b.H Finset.univ) 3000000 := by
  constructor
  · intro m
    simp [raw]
  · intro m
    have c := b.cap_values cap (site m)
    rw [raw,Ticket.count]
    omega
  · intro t
    have c := (b.cap_width cap t).1
    cases t <;> simp only [marks] <;> omega
  · intro t
    have c := (b.cap_width cap t).2
    change b.len t + 2 ≤ 3000000
    omega
  · exact b.raw_cost
  · intro S j hj
    let t := Ticket.next j ⟨S,hj⟩
    refine ⟨t,fun i h => Finset.mem_image_of_mem _ h,Set.mem_singleton _,?_⟩
    have d := b.delta t
    rw [b.exact_width,matchH] at d
    exact d
  · intro S
    refine ⟨Ticket.total S,fun i h => Finset.mem_image_of_mem _ h,Set.mem_singleton _,?_⟩
    have d := b.delta (.total S)
    rw [b.exact_width] at d
    rw [← matchH]
    exact d
  · intro j
    exact ⟨.tag j,by simp [system,Ticket.ctx],rfl,Set.mem_insert _ _,by
      change none ∈ ({some j,none} : Set (Option Point))
      simp,b.tag_cost j⟩
  · exact Ticket.outside

theorem reduction (cap : b.H Finset.univ ≤ 2999800) (matchH : b.H = target 128) :
    Achievable 128 3000000 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI := Fintype.ofFinite (GaloisField 2 7)
  letI := Fintype.ofFinite G
  have q : Fintype.card (GaloisField 2 7) = 128 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 7 (by decide)]
    decide
  apply (b.finished q cap matchH).achieve (by decide) q
  · rw [q]
    exact b.records_paid
  · rw [q]
    exact b.labels_paid

end Source
end
end GuardedDuality.Channel
