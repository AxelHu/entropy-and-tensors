import ValuedHulls.Branching

/-! A multiple exchange lemma for counting optimal partitions. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E C : Type*} [Fintype E] {A : Finset C} {F : Finset (E → C)}
  {m : ℕ} {c : C}

lemma Switches.erase (ha : Switches A F) (c : C) (t : Finset E) :
    Switches (A.erase c) (pin F c t) := by
  intro σ hσ a ha' b hb hab s hs
  obtain ⟨hσ',ht⟩ := mem_pin.mp hσ
  obtain ⟨hne,hmem⟩ := mem_erase.mp ha'
  obtain ⟨hne',hmem'⟩ := mem_erase.mp hb
  obtain ⟨τ,hτ,hsub,hnew,hfix⟩ := ha σ hσ' a hmem b hmem' hab s hs
  exact ⟨τ,mem_pin.mpr ⟨hτ,by rw [hfix c hne.symm hne'.symm]; exact ht⟩,hsub,hnew,hfix⟩

theorem exchange_count (hf : ∀ σ ∈ F, Balanced m σ) (ha : Switches A F)
    (hne : F.Nonempty) : (#A).factorial ^ m ≤ #F := by
  induction A using Finset.induction_on generalizing F with
  | empty =>
    simpa using Finset.card_pos.mpr hne
  | @insert c A hc ih =>
    have hc' := mem_insert_self c A
    have ht (t : Finset E) (_ : #t = m) (hne' : (pin F c t).Nonempty) :
        (#A).factorial ^ m ≤ #(pin F c t) := by
      have h := ha.erase c t
      rw [erase_insert hc] at h
      exact ih (fun σ hσ => hf _ (mem_pin.mp hσ).1) h hne'
    have h₀ : pin F c ∅ = F := by ext; simp
    have e := pin_bound hf ha hc' ht (s:=∅) (h₀.symm ▸ hne)
    rw [card_insert_of_notMem hc,Nat.factorial_succ,mul_pow]
    simpa [h₀,hc] using e

#print axioms exchange_count

end ValuedHulls
