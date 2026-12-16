import AssignedGaps

/-!
Independent statements of the discrete results, without custom types or
predicates in the interfaces.  These are not the dimension assertion.
-/

namespace PrescribedViews
open Finset
open scoped Classical

/-- Countably many real rates, bounded discrepancy on every interval,
    separation on both clocks, constants independent of all shifts. -/
theorem two_clock_schedule {ρ : ℕ → ℝ} {β : ℝ} (hr : ∀ i, 0 ≤ ρ i)
    (hs : Summable ρ) (hl : (∑' i,ρ i) < β) (hu : β ≤ 1) :
    ∃ (C : ℝ) (K : ℕ → ℝ), ∀ q : ℕ → ℤ, ∃ S : ℕ → Set ℤ,
       (∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j,
          x ≠ y ∧ 2 ≤ |(x-q i)-(y-q j)|) ∧
       (∀ j, ∀ a b : ℤ, a ≤ b →
         |(#((Ico a b).filter (· ∈ S j)) : ℝ) - ρ j * (b - (a:ℝ))| ≤ K j) ∧
       (∀ a b : ℤ, a ≤ b →
          (#((Ico a b).filter (fun x => ∃ i, x ∈ S i)) : ℝ) ≤ β*(b-(a:ℝ))+C) := by
  obtain ⟨C,K,h⟩ := AssignedGaps.two_clocks hr hs hl hu
  refine ⟨C,K,?_⟩
  intro q
  obtain ⟨S,he,hh,hf⟩ := h q
  refine ⟨S,he,?_,?_⟩
  · intro j a b h
    rw [←AssignedGaps.cnt_eq_card]
    exact hh j a b h
  · intro a b h
    have hv := hf a b h
    rw [AssignedGaps.cnt_eq_card] at hv
    exact hv

/-- Disjoint mixed-radix blocks: on an active block the phase is close
    to an integer on the entire final cylinder. The other digits are free. -/
theorem simultaneous_digits {R : ℕ → ℕ} {active : ℕ → Bool}
    {bias step : ℕ → ℝ} {symbol : ℕ → ℕ}
    (hr : ∀ i, 0 < R i)
    (h : ∀ i, if active i then 2 ≤ |step i| * R i else symbol i < R i) (n : ℕ) :
    ∃ d : ℕ, d < ∏ j ∈ range n,R j ∧
      ∀ x : ℝ, d ≤ (∏ j ∈ range n, (R j:ℝ))*x →
         (∏ j ∈ range n, (R j:ℝ))*x < d+1 →
           0 ≤ x ∧ x < 1 ∧ ∀ i < n, if active i then
             ∃ z : ℤ, |bias i + step i*((∏ j ∈ range (i+1),(R j:ℝ))*x)-z| ≤ 2*|step i|
           else ⌊(∏ j ∈ range (i+1),(R j:ℝ))*x⌋₊ % R i = symbol i :=
  AssignedGaps.steering hr h n

#print axioms two_clock_schedule
#print axioms simultaneous_digits

end PrescribedViews
