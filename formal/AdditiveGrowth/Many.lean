import AdditiveGrowth.Growth

/-! Any number of summands, including the empty family. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E]
variable {m : ℕ} {ε ρ : ℝ} {A B : Finset E}

lemma rejects_left (h : rejects (B + A) m ε ρ) (ha : A.Nonempty) :
    rejects B m ε ρ := by
  obtain ⟨a,ha⟩ := ha
  intro b hb v hv hp
  obtain ⟨j,hj,H⟩ := h (b+a) (mem_add.mpr ⟨b,hb,a,ha,rfl⟩) v hv hp
  refine ⟨j,hj,?_⟩
  intro b' hb'
  have H' := H (b'+a) (mem_add.mpr ⟨b',hb',a,ha,rfl⟩)
  rwa [add_right_comm,dist_add_right] at H'

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem many_log (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ (ρ : ℝ) (B : Finset E) {ι : Type*} (I : Finset ι) (A : ι → Finset E),
    B.Nonempty → (∀ i ∈ I, (A i).Nonempty) → (∀ i ∈ I, separated (A i) ρ) →
      rejects (B + ∑ i ∈ I, A i) m ε ρ →
        Real.log #B + c * (∑ i ∈ I, Real.log #(A i)) ≤ Real.log #(B + ∑ i ∈ I, A i) := by
  obtain ⟨c,hc,hg⟩ := log_growth (E := E) m hε
  refine ⟨c,hc,?_⟩
  intro ρ B ι I A hb ha hs hr
  suffices (B + ∑ i ∈ I, A i).Nonempty ∧
      Real.log #B + c * (∑ i ∈ I, Real.log #(A i)) ≤ Real.log #(B + ∑ i ∈ I, A i)
    from this.2
  induction I using Finset.induction_on with
  | empty => simpa using hb
  | @insert i I hi ih =>
    rw [sum_insert hi,add_comm (A i),← add_assoc] at hr
    obtain ⟨h',h''⟩ := ih (fun k hk => ha k (mem_insert_of_mem hk))
      (fun k hk => hs k (mem_insert_of_mem hk)) (rejects_left hr (ha i (mem_insert_self _ _)))
    have he := hg ρ (A i) _ (ha i (mem_insert_self _ _)) h'
      (hs i (mem_insert_self _ _)) (rejects_left hr (ha i (mem_insert_self _ _)))
    rw [sum_insert hi,sum_insert hi,add_comm (A i),← add_assoc B]
    exact ⟨h'.add (ha i (mem_insert_self _ _)),by linarith only [he,h'']⟩

end AdditiveGrowth
