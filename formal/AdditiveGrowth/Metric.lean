import AdditiveGrowth.Budget
import AdditiveGrowth.Many

/-! Quantitative finite-resolution estimate for any number of summands. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma card_fee {X Y : Type*} {S : Finset X} {U : Finset Y} {d K : ℕ}
    (hs : S.Nonempty) (h : #S ≤ #U * K ^ d) :
    Real.log #S ≤ Real.log #U + d * Real.log K := by
  have hp : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr hs
  have hh : (#S:ℝ) ≤ (#U:ℝ) * (K:ℝ)^d := by exact_mod_cast h
  have hp' := hp.trans_le hh
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp'.ne'
  rw [← Real.log_pow,← Real.log_mul h₁ h₂]
  exact Real.log_le_log hp hh

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma nonempty_sum {ι : Type*} {A : ι → Finset E} {B : Finset E}
    {I : Finset ι} (hb : B.Nonempty) (ha : ∀ i ∈ I, (A i).Nonempty) :
    (B + ∑ i ∈ I, A i).Nonempty := by
  induction I using Finset.induction_on with
  | empty => simpa using hb
  | @insert i I hi ih =>
    rw [sum_insert hi,add_comm (A i),← add_assoc]
    exact (ih fun j hj => ha j (mem_insert_of_mem hj)).add (ha i (mem_insert_self _ _))

theorem metric_many (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c > (0:ℝ), ∃ C : ℕ, 0 < C ∧
    ∀ {ι : Type*} (I : Finset ι) (A : ι → Finset E) (B U : Finset E) (Y : Set E)
      (s : ℝ), 0 < s → B.Nonempty → (∀ i ∈ I, (A i).Nonempty) →
      separated B s → (∀ i ∈ I, separated (A i) s) → avoids Y m ε →
      closeTo (B + ∑ i ∈ I, A i) Y (ε*s/16) → closeTo (B + ∑ i ∈ I, A i) U s →
        Real.log #B + c * ∑ i ∈ I, Real.log #(A i) ≤
          Real.log #U + finrank ℝ E * Real.log (C * ((#I:ℝ)+1)) := by
  obtain ⟨c,hc,hg⟩ := many_log (E := E) m (half_pos he)
  obtain ⟨C,hC,hbudget⟩ := budget E he
  refine ⟨c,hc,C,hC,?_⟩
  intro ι I A B U Y s hs hb ha hsb hsa hy hcl hu
  obtain ⟨f,hf,hS,hpack⟩ := hbudget I A B U s hs hu
  have hs' := fun x => (hf x).1
  have h₁ := hsb.image hs hs'
  have h₂ := fun i hi => (hsa i hi).image hs hs'
  have hn := fun i hi => (ha i hi).image f
  have hh := hg (s/2) (B.image f) I (fun i => (A i).image f) (hb.image f) hn
    (fun i hi => (h₂ i hi).1) ((hS.trans hcl).rejects hy he (by linarith))
  have heq : (∑ i ∈ I, Real.log #((A i).image f)) = ∑ i ∈ I, Real.log #(A i) :=
    sum_congr rfl (fun i hi => by rw [(h₂ i hi).2])
  have hh' := hh.trans (card_fee (nonempty_sum (hb.image f) hn) hpack)
  rw [h₁.2,heq,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hh'
  exact hh'

end AdditiveGrowth
