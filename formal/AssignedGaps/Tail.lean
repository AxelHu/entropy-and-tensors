import AssignedGaps.TailStep

/-! Scheduling a countable tail with a uniform minimum spacing on both clocks. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

def Compatible (S : ℕ → Times) (q : ℕ → ℤ) (R : ℤ) : Prop :=
  ∀ i j : ℕ, ∀ x ∈ S i, ∀ y ∈ S j, i ≠ j ∨ x ≠ y →
     R ≤ |x-y| ∧ R ≤ |(x-q i)-(y-q j)|

private def next (S : ℕ → Times) (q : ℕ → ℤ) (R : ℤ) (r : ℕ → ℝ) (j : ℕ) : Times :=
  if h : ∃ T : Times, T ⊆ offer S q R j ∧ Fits T (r j) (budget j) ∧ Spaced T R
  then h.choose else ∅

private def build (q : ℕ → ℤ) (R : ℤ) (r : ℕ → ℝ) (j : ℕ) : Times :=
  next (fun i => if _ : i < j then build q R r i else ∅) q R r j
termination_by j

theorem reserve_tail {R : ℤ} {r : ℕ → ℝ}
    (hR : 0 < R) (hr : ∀ i, 0 ≤ r i)
    (hcost : ∀ n, (∑ i ∈ range n,r i)* (20*R) ≤ 1) (q : ℕ → ℤ) :
    ∃ S : ℕ → Times, (∀ j, Fits (S j) (r j) (budget j)) ∧ Compatible S q R := by
  let S := build q R r
  have spec : ∀ j, S j ⊆ offer S q R j ∧ Fits (S j) (r j) (budget j) ∧ Spaced (S j) R := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      let F (i : ℕ) := if _ : i < j then S i else ∅
      have he i (hi : i < j) : F i = S i := dif_pos hi
      have ht := tail_step hR hr (hcost (j+1))
        (S:=F) (fun i h => (he i h).symm ▸ (ih i h).2.1) q
      have hu : S j = next F q R r j := by
        change build q R r j = _
        rw [build]
      have ho : offer F q R j = offer S q R j := by
        ext t
        simp only [offer,Set.mem_setOf_eq]
        exact forall_congr' (fun i => forall_congr' (fun hi => by rw [he i hi]))
      rw [hu,next,dif_pos ht,←ho]
      exact ht.choose_spec
  have one {i j : ℕ} {x y : ℤ} (hi : x ∈ S i) (hj : y ∈ S j) (hij : i < j) :
      R ≤ |x-y| ∧ R ≤ |(x-q i)-(y-q j)| := by
    obtain ⟨h1,h2⟩ := (spec j).1 hj i hij
    constructor
    · apply le_of_not_gt; intro h;exact h1 ⟨x,hi,by simpa using h⟩
    · apply le_of_not_gt; intro h
      exact h2 ⟨x,hi,by rw [show x-(y+(q i-q j))=(x-q i)-(y-q j) by ring];exact h⟩
  refine ⟨S,fun j => (spec j).2.1,?_⟩
  intro i j x hx y hy h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact one hx hy h'
  · subst j
    have hi := (spec i).2.2 x hx y hy (h.resolve_left (not_not.mpr rfl))
    simpa using hi
  · rw [abs_sub_comm x y,abs_sub_comm (x-q i) (y-q j)]
    exact one hy hx h'

def times₁ (S : ℕ → Times) : Times := {x | ∃ i, x ∈ S i}
def times₂ (S : ℕ → Times) (q : ℕ → ℤ) : Times := {x | ∃ i, x ∈ move (S i) (q i)}

theorem Compatible.first {S : ℕ → Times} {q : ℕ → ℤ} {R : ℤ} (h : Compatible S q R) :
    Spaced (times₁ S) R := by
  rintro x ⟨i,hi⟩ y ⟨j,hj⟩ hn
  exact (h i j x hi y hj (.inr hn)).1

theorem Compatible.second {S : ℕ → Times} {q : ℕ → ℤ} {R : ℤ} (h : Compatible S q R) :
    Spaced (times₂ S q) R := by
  rintro x ⟨i,hi⟩ y ⟨j,hj⟩ hn
  have hu := (h i j (x+q i) hi (y+q j) hj (by
    by_cases hij : i = j
    · subst j;right;simpa
    · exact .inl hij)).2
  simpa using hu
end

end AssignedGaps
