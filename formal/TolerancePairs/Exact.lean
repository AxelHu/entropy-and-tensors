import TolerancePairs.Through
import TolerancePairs.Attach

/-! The local potential condition holds on any link inside a simplex. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {K : Family V} {x : V} {W B : Finset V}
  {w : V → V → ℤ}

lemma extend (hk : Closed K) (hc : Collapses 2 K) (hx : x ∉ W)
    (hw : Flat (link K x) W w) :
    ∃ f : V → V → ℤ, Flat K W f ∧ Agree K x W f w := by
  induction hc with
  | empty => exact ⟨fun _ _ => 0,by simp [Flat],by simp [Agree]⟩
  | @step K a b ha hb _ ih =>
    have hs : link (cut K a) x ⊆ link K x := fun S h =>
      mem_link.mpr (mem_filter.mp (mem_link.mp h)).1
    obtain ⟨f,hf,hm⟩ := ih (hk.cut _) (fun S h => hw _ (hs h))
    by_cases h : x ∈ a
    · exact through hk ha hb h hx hf hm hw
    exact attach hk ha hb h hf hm hw

theorem exact_link (hk : Closed K) (hc : Collapses 2 K)
    (hb : B ∈ K) (hx : x ∉ B) : Exact (link K x) B := by
  intro W hw w hw'
  obtain ⟨f,hf,hm⟩ := extend hk hc (fun h => hx (hw h)) hw'
  obtain ⟨g,hg⟩ := hf W (hk hw hb) Subset.rfl
  refine ⟨g,?_⟩
  intro i hi j hj he
  rw [← hm _ hi _ hj (mem_link.mp he),hg _ hi _ hj]

#print axioms exact_link

end TolerancePairs
