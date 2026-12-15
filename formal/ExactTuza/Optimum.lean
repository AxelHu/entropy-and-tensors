import ExactTuza.Signed

/-! The signed objective: sharp upper bound, equality, and the exact overlap term in the stability window. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

variable {u n : ℕ} {v M : ℝ}

theorem signed (s : Sys ι V a b) (hb : 2 ≤ b) (ha : threshold b ≤ a)
    (hv : 3*(threshold b:ℝ) ≤ 4*(a+v)) (hc : Ceiling a b v M) :
    s.objective v ≤ M ∧
      (s.objective v = M ↔ ∃ n, s.Standard n ∧ price a b v n = M) := by
  obtain ⟨u,h⟩ := effective hb ha hv
  have he := s.trace.cap_signed h hc
  have hn := s.capacity_le v
  refine ⟨hn.trans he,?_⟩
  constructor
  · intro ht
    obtain ⟨n,hg,hp⟩ := s.near_signed h hc (by rw [ht,sub_self,mul_zero]; positivity)
    have hh := le_antisymm hn (he.trans_eq ht.symm)
    exact ⟨n,⟨hg,(s.capacity_eq v).mp hh⟩,hp.symm.trans (hh.symm.trans ht)⟩
  rintro ⟨n,hg,rfl⟩
  exact ((s.capacity_eq v).mpr hg.2).trans (hg.1.cap v)

def overlap (s : Sys ι V a b) :=
  (∑ i ∈ s.I, #(s.outer i)) - #(s.I.biUnion s.outer)

lemma full_slots (he : ∀ i ∈ s.I, #(s.B i) = a) :
    s.slots = ∑ i ∈ s.I, #(s.outer i) := by
  apply sum_congr rfl
  intro i hi
  have := he i hi
  have := s.outer_sum i
  omega

lemma capacity_gap (he : ∀ i ∈ s.I, #(s.B i) = a) (v : ℝ) :
    s.trace.capacity v = s.objective v + s.overlap := by
  rw [trace_value,objective,space_size,Nat.cast_add,full_slots he,overlap,
    Nat.cast_sub card_biUnion_le]
  ring

theorem stability (s : Sys ι V a b) (h : Effective a b v u) (hc : Ceiling a b v M)
    (he : ∀ i ∈ s.I, #(s.B i) = a)
    (hn : (4096:ℝ)*b*lossFactor b (1024*b)*(M-s.objective v) ≤ u) :
    ∃ n, s.Core n ∧ (s.overlap:ℝ) = M-s.objective v-(M-price a b v n) := by
  obtain ⟨n,hg,hp⟩ := s.near_signed h hc hn
  rw [capacity_gap he] at hp
  exact ⟨n,hg,by linarith⟩

#print axioms signed
#print axioms stability

end Sys

end ExactTuza
