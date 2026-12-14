import CommutingGraph.Rigidity
import CommutingGraph.Tables
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A bounded-index family with errors tending to zero. Minimize the integer price before choosing cutoffs. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

structure Candidate (p s q : ℕ) {H : Type} [Group H] (K U : Subgroup H) : Prop where
  normal : K.Normal
  two : Two K
  pay : budget K ≤ p
  within : U ≤ K
  idx : U.index ≤ s
  bound : price K U ≤ q

variable {I : Type*} {u : Ultrafilter I} {A : I → FG} {p s q b : ℕ}

lemma pick {W : I → Type*} [∀ i, Nonempty (W i)] {P : ∀ i, W i → Prop}
    (he : ∀ᶠ i in u, ∃ x, P i x) : ∃ f : ∀ i, W i, ∀ᶠ i in u, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i),he.mono fun _ hi => Classical.epsilon_spec hi⟩

def feasible (u : Ultrafilter I) (A : I → FG) (p q : ℕ) :=
  ∃ s, ∀ᶠ i in u, ∃ K U : Subgroup (A i).G, Candidate p s q K U

lemma begin_search (hc : ∀ᶠ i in u, (b:ℝ)⁻¹ ≤ commProb (A i).G) (hb : 0 < b) :
    feasible u A (elementary b) (elementary b) := by
  refine ⟨elementary b,hc.mono fun i hi => ?_⟩
  obtain ⟨K,hn,ht,hp⟩ := elementary_budget hb hi
  exact ⟨K,K,hn,ht,hp,le_rfl,(budget_idx _).trans hp,(price_init _).trans hp⟩

lemma refine_search {K U : ∀ i, Subgroup (A i).G}
    (h : ∀ᶠ i in u, Candidate p s q (K i) (U i))
    (hmin : ∀ d < q, ¬feasible u A p d) (M : ℕ) (hm : 0 < M) :
    ∀ᶠ i in u, ready (K i) (U i) M := by
  by_contra hr
  have hn := Ultrafilter.eventually_not.mpr hr
  have hq : 0 < q := by
    obtain ⟨i,hi⟩ := h.exists
    exact (price_pos _ _).trans_le hi.bound
  apply hmin (q / 2) (by omega)
  refine ⟨s*M,(h.and hn).mono ?_⟩
  rintro i ⟨hi,ht⟩
  obtain ⟨W,hw,hs,hb⟩ := (step hi.two hi.within hm).resolve_left ht
  refine ⟨K i,W,hi.normal,hi.two,hi.pay,hw.trans hi.within,
    hs.trans (Nat.mul_le_mul_right M hi.idx),?_⟩
  have := hb.trans hi.bound
  omega

theorem uniform_search (hc : ∀ᶠ i in u, (b:ℝ)⁻¹ ≤ commProb (A i).G) (hb : 0 < b) :
    ∃ (s q : ℕ) (K U : ∀ i, Subgroup (A i).G),
      (∀ᶠ i in u, Candidate (elementary b) s q (K i) (U i)) ∧
      ∀ M : ℕ, 0 < M → ∀ᶠ i in u, ready (K i) (U i) M := by
  have he : ∃ q, feasible u A (elementary b) q := ⟨_,begin_search hc hb⟩
  obtain ⟨s,hs⟩ := Nat.find_spec he
  obtain ⟨K,hk⟩ := pick hs
  obtain ⟨U,hu⟩ := pick hk
  exact ⟨s,_,K,U,hu,refine_search hu (fun _ => Nat.find_min he)⟩

end CommutingGraph
