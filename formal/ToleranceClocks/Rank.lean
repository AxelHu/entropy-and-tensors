import ToleranceClocks.Greedy
import ToleranceClocks.Renew

/-! The new monotone score records the selected ranks and the paid labels. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V]

def marks (c : Clock V) (t : ℕ) (S : Finset V) := (select c t S).choose

lemma winner (c : Clock V) (t : ℕ) (S : Finset V) :
    Winners c t S (marks c t S) := (select c t S).choose_spec

def ticket (c : Clock V) (t : ℕ) (S : Finset V) : LinearExtension (Ticket V) :=
  toLinearExtension ⟨marks c t S,paid c S (marks c t S)⟩

lemma tickets_monotone (c : Clock V) (t : ℕ) : Monotone (ticket c t) := by
  intro S T h
  apply toLinearExtension.monotone
  change First (marks c t S) (marks c t T) ∨ marks c t S = marks c t T ∧
    paid c S (marks c t S) ⊆ paid c T (marks c t T)
  by_cases e : marks c t S = marks c t T
  · refine .inr ⟨e,?_⟩
    rw [e]
    exact union_subset_union Subset.rfl (sdiff_subset_sdiff h Subset.rfl)
  exact .inl ((winner c t S).priority (winner c t T) h e)

lemma ticket_eq (c : Clock V) (t : ℕ) (T S : Finset V) :
    ticket c t T = ticket c t S ↔
      marks c t T = marks c t S ∧ paid c T (marks c t S) = paid c S (marks c t S) := by
  change (Ticket.mk (marks c t T) (paid c T (marks c t T))) =
    (Ticket.mk (marks c t S) (paid c S (marks c t S))) ↔ _
  rw [Ticket.mk.injEq]
  apply and_congr_right
  intro e
  rw [e]

theorem interval (c : Clock V) (t : ℕ) (S T : Finset V) :
    ticket c t T = ticket c t S ↔
      paid c S (marks c t S) ⊆ T ∧ T ⊆ S ∪ panel c (marks c t S) := by
  rw [ticket_eq]
  constructor
  · rintro ⟨e,he⟩
    have h := winner c t T
    rw [e] at h
    exact (paid_iff (winner c t S).1 h.1).mp he
  rintro ⟨h1,h2⟩
  exact ⟨(winner c t T).unique ((winner c t S).renew h1 h2),paid_eq h1 h2⟩

#print axioms interval

end ToleranceClocks
