import ExactTuza.Optimum
import ToleranceClocks.Lower

/-! Critical hypergraphs with nonempty edges give set-pair systems of the same support and the same row count. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

open ToleranceClocks

variable {ι V : Type} [DecidableEq V] {I : Finset ι} {E : ι → Finset V}
  {a b : ℕ} {v M : ℝ}

lemma full_witness {i : ι} {D : Finset V} (h : Critical b I E)
    (hw : Witness b I E i D) (hE : (E i).Nonempty) : #D = b := by
  apply le_antisymm hw.1
  by_contra! hn
  obtain ⟨x,hx⟩ := hE
  apply h.2 (insert x D) ((card_insert_le _ _).trans hn)
  intro j hj
  by_cases e : j=i
  · exact ⟨x,by rwa [e],mem_insert_self _ _⟩
  obtain ⟨z,hz,hd⟩ := hw.2.2 _ hj e
  exact ⟨z,hz,mem_insert_of_mem hd⟩

def Models (s : Sys ι V a b) (I : Finset ι) (E : ι → Finset V) :=
  s.I=I ∧ s.B=E ∧ s.space = I.biUnion E

lemma critical_view (h : Critical b I E) (hn : ∀ i ∈ I, (E i).Nonempty)
    (he : ∀ i ∈ I, #(E i) ≤ a) : ∃ s : Sys ι V a b, Models s I E := by
  have hw (i : ι) : ∃ D, i ∈ I → Witness b I E i D := by
    by_cases hi : i ∈ I
    · obtain ⟨D,hD⟩ := h.1 _ hi
      exact ⟨D,fun _ => hD⟩
    exact ⟨∅,fun e => (hi e).elim⟩
  choose Q hQ using hw
  have hx : Crossed I E Q :=
    ⟨fun i hi => (hQ _ hi).2.1.symm,fun i hi j hj en => (hQ _ hj).2.2 i hi en⟩
  refine ⟨⟨I,E,Q,hx,he,fun i hi => full_witness h (hQ _ hi) (hn _ hi)⟩,rfl,rfl,?_⟩
  apply union_eq_left.mpr
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
  exact saturation h (hn _ hi) (hQ _ hi) he

lemma Models.read {s : Sys ι V a b} (hm : Models s I E) (v : ℝ) :
    s.objective v = (#(I.biUnion E):ℝ) + v* #I := by
  rw [Sys.objective,hm.1,hm.2.2]

theorem critical_weighted (h : Critical b I E) (hn : ∀ i ∈ I, (E i).Nonempty)
    (he : ∀ i ∈ I, #(E i) ≤ a) (hb : 2 ≤ b) (ha : threshold b ≤ a)
    (hv : 3*(threshold b:ℝ) ≤ 4*(a+v)) (hc : Ceiling a b v M) :
    (#(I.biUnion E):ℝ)+v* #I ≤ M ∧
    ((#(I.biUnion E):ℝ)+v* #I = M ↔
      ∃ s : Sys ι V a b, Models s I E ∧ ∃ n, s.Standard n ∧ price a b v n = M) := by
  obtain ⟨s,hm⟩ := critical_view h hn he
  have ht := s.signed hb ha hv hc
  rw [hm.read] at ht
  refine ⟨ht.1,fun he => ⟨s,hm,ht.2.mp he⟩,?_⟩
  rintro ⟨t,hm',h'⟩
  rw [← hm'.read]
  exact (t.signed hb ha hv hc).2.mpr h'

#print axioms critical_weighted

end ExactTuza
