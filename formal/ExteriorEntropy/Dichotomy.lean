import ExteriorEntropy.Alternative

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable [FiniteDimensional K V] [Finite K] {m e : ℕ}

/-- Two cutoffs in a large family. A pivot charges a link one degree lower;
failing this, one harvests either d single-site slices, or e richer slices
each worth a times as much. No assumption on ambient dimension. -/
theorem two_cutoffs (hs : uniform s r) (hr : 1 < r) (hq : 8 ≤ Nat.card K^r)
    (hn : 2*(4*(width s+2))^r ≤ s.card)
    (ha : Nat.card K ^ (a*(r-1)*r+r) ≤ n)
    (h : 16*((width s+d)*Nat.card K^(r+d)*n +
      (width s+e)*Nat.card K^((a+1)*r+e)*m) < s.card*Nat.card K^r) :
    hasPivot s r k m ∨ batchPrice s r k 1 d ∨ batchPrice s r k a e := by
  obtain ⟨X,hx,hm⟩ := available hs hq hn
  by_cases hp : hasPivot s r k m
  · exact Or.inl hp
  let p : Dual K V → Prop := fun x => (through s x).card ≤ n
  let Y := X.filter p
  let Z := X.filter fun x => ¬ p x
  have hy : ∀ x ∈ Y, usable s x := fun x h => hx x (mem_filter.mp h).1
  have hz : ∀ x ∈ Z, usable s x := fun x h => hx x (mem_filter.mp h).1
  by_cases hd : (width s+d)*Nat.card K^(r+d) < Y.card
  · refine Or.inr (Or.inl ?_)
    exact batch_price hs le_rfl (by simpa using one_site hs hr hy k) hd
  have he : (width s+e)*Nat.card K^((a+1)*r+e) < Z.card := by
    by_contra! ht
    apply h.not_ge
    apply hm.trans
    rw [←mass_cut s X p]
    exact Nat.mul_le_mul_left _
      (Nat.add_le_add (mass_small (le_of_not_gt hd) (fun _ h => (mem_filter.mp h).2))
        (mass_small ht (pivot_or_bound hs hz hp)))
  have hl : ∀ x ∈ Z, Nat.card K ^ (a*(r-1)*r+r) < (through s x).card :=
    fun _ h => ha.trans_lt (lt_of_not_ge (mem_filter.mp h).2)
  exact Or.inr (Or.inr (batch_price hs (by rw [Nat.succ_mul];omega)
    (medium hs hr hz hl k) he))

end ExteriorEntropy
end
