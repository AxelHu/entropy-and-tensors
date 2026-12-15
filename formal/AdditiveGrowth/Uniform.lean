import AdditiveGrowth.Absorb

/-! A single exponent and a single loss work for arbitrarily many independent perturbations. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem uniform_many (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c > (0:ℝ), ∃ K : ℝ, ∀ {ι : Type*} (I : Finset ι)
      (A : ι → Finset E) (B U : Finset E) (Y : Set E) (s : ℝ),
      0 < s → B.Nonempty → (∀ i ∈ I, (A i).Nonempty) →
      separated B s → (∀ i ∈ I, separated (A i) s) → avoids Y m ε →
      closeTo (B + ∑ i ∈ I, A i) Y (ε*s/16) → closeTo (B + ∑ i ∈ I, A i) U s →
        Real.log #B + c * ∑ i ∈ I, Real.log #(A i) ≤ Real.log #U + K := by
  obtain ⟨c,hc,C,hC,hg⟩ := metric_many (E := E) m he
  obtain ⟨K,hK⟩ := absorb hc hC (finrank ℝ E)
  refine ⟨c/2,half_pos hc,K,?_⟩
  intro ι I A B U Y s hs hb ha hsb hsa hy hcl hu
  induction I using Finset.strongInductionOn generalizing B with
  | _ I ih =>
    by_cases hn : ∀ i ∈ I, 2 ≤ #(A i)
    · have h := hg I A B U Y s hs hb ha hsb hsa hy hcl hu
      have h' := hK _ _ (many_terms hn)
      linarith only [h,h']
    push Not at hn
    obtain ⟨i,hi,hlt⟩ := hn
    have hpos := card_pos.mpr (ha i hi)
    obtain ⟨x,hx⟩ := card_eq_one.mp (show #(A i) = 1 by omega)
    have heq : B + ∑ j ∈ I, A j = B + {x} + ∑ j ∈ I.erase i, A j := by
      rw [← add_sum_erase I A hi,hx,add_assoc]
    rw [heq] at hcl hu
    obtain ⟨h₁,h₂⟩ := translate hsb x
    have hb' : (B + {x}).Nonempty := hb.add (singleton_nonempty x)
    have ha' (j : ι) (hj : j ∈ I.erase i) : (A j).Nonempty := ha j (mem_of_mem_erase hj)
    have hsa' (j : ι) (hj : j ∈ I.erase i) : separated (A j) s := hsa j (mem_of_mem_erase hj)
    rw [← add_sum_erase I _ hi,hx,card_singleton,Nat.cast_one,Real.log_one,zero_add]
    rw [←h₂]
    apply ih (I.erase i) (erase_ssubset hi)
    · exact hb'
    · exact ha'
    · exact h₁
    · exact hsa'
    · exact hcl
    · exact hu

end AdditiveGrowth
