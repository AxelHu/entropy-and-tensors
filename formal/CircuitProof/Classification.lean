import CircuitProof.Bundle

/-! A necessary and sufficient condition for ordinary CS from a binary
circuit with at least three slots. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

theorem proof_of_cut (size : 3 ≤ Fintype.card C) (z : X) (cut : Cut B M f b) :
    Proves (ask B M f b) := by
  obtain ⟨K,fin,S,uniq,good⟩ := cut
  letI : Fintype K := fin
  let A (u : Finset K) := {j | ∃ k ∈ u, j ∈ S k}
  have all : ∀ u : Finset K, Bundle B M f b (A u) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      apply bundle size
      · intro x
        simp [A]
      · intro cov
        obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
        obtain ⟨j,⟨k,hk,_⟩,_⟩ := cov c
        exact (notMem_empty k hk).elim
    | @insert k u hk ih =>
      have e : A (insert k u) = S k ∪ A u := by
        ext j
        simp [A,or_and_right,exists_or]
      rw [e]
      apply (bundle size (good k).1 (good k).2).join z ih
      rintro j hj h ⟨l,hl,w⟩
      exact hk ((uniq _ hj).unique w h ▸ hl)
  apply (all univ).close
  intro j hj
  obtain ⟨k,hk,_⟩ := uniq _ hj
  exact ⟨k,mem_univ k,hk⟩

theorem classification (size : 3 ≤ Fintype.card C) (z : X) (hz : ∀ j, B j z = 0) :
    Proves (ask B M f b) ↔ Cut B M f b :=
  ⟨cut_of_proof z hz,proof_of_cut size z⟩

abbrev readout (J : Type) [Fintype J] : J → (circ J).X → F := (circ J).r

lemma rel_full {A : Set J} (r : Rel (readout J) A) {j : J} (hj : j ∈ A) :
    ∀ i, i ∈ A := full hj fun x y ↦ (r x).trans (r y).symm

theorem missing (j : J) (hj : j ∈ M) (m : J) (hm : m ∉ M)
    (onto : ∀ c, ∃ i ∈ M, f i = c) :
    ¬ Proves (ask (readout J) M f b) := by
  intro h
  let z : (circ J).X := ⟨fun _ ↦ 0,by simp⟩
  obtain ⟨K,fin,S,uniq,good⟩ := cut_of_proof z (fun _ ↦ rfl) h
  obtain ⟨k,hk,_⟩ := uniq _ hj
  have all := rel_full (good k).1 hk
  have cov : Covers M f (S k) := by
    intro c
    obtain ⟨i,h'⟩ := onto c
    exact ⟨i,all i,h'⟩
  exact hm (((good k).2 cov).1 (all m))

end
end CircuitProof
