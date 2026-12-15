import DiagonalOverlap.Stack

/-! Selecting a covariance packet using only its revealed variances. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {J : Type*}

theorem packet_exists (f : J → ℝ) (s : Finset J) (hu : ∀ i ∈ s, f i ≤ 1)
    (hs : 1 ≤ ∑ i ∈ s, f i) :
    ∃ t ⊆ s, 1 ≤ ∑ i ∈ t, f i ∧ ∑ i ∈ t, f i ≤ 2 := by
  induction s using Finset.induction_on with
  | empty => norm_num at hs
  | @insert a s ha ih =>
    by_cases h : 1 ≤ ∑ i ∈ s, f i
    · obtain ⟨t,ht,ht'⟩ := ih (fun i hi => hu i (mem_insert_of_mem hi)) h
      exact ⟨t, ht.trans (subset_insert _ _), ht'⟩
    · refine ⟨_, Subset.rfl, hs, ?_⟩
      rw [sum_insert ha]
      exact (add_le_add (hu a (mem_insert_self _ _)) (le_of_not_ge h)).trans (by norm_num)

def qualifies (f : J → ℝ) (t : Finset J) : Prop :=
  1 ≤ ∑ i ∈ t, f i ∧ ∑ i ∈ t, f i ≤ 2

def packet (f : J → ℝ) (s : Finset J) : Finset J :=
  if h : ∃ t ⊆ s, qualifies f t then Classical.choose h else ∅

theorem packet_ok (f : J → ℝ) (s : Finset J) (hu : ∀ i ∈ s, f i ≤ 1)
    (hs : 1 ≤ ∑ i ∈ s, f i) :
    packet f s ⊆ s ∧ qualifies f (packet f s) := by
  have h : ∃ t ⊆ s, qualifies f t := packet_exists f s hu hs
  rw [packet, dif_pos h]
  exact Classical.choose_spec h

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι]

def success (v : Ω → J → ℝ) (s : Ω → Finset J) : Finset Ω :=
  univ.filter fun w => packet (v w) (s w) ⊆ s w ∧ qualifies (v w) (packet (v w) (s w))

/-- A common underlying probability space suffices. Once the selected
variances dominate the stacked score, they yield a packet with a uniform
positive probability, even when the scores are correlated. -/
theorem packet_probability (μ : Law Ω) (X : ι → Ω → ℝ)
    (v : Ω → J → ℝ) (s : Ω → Finset J)
    {c C r : ℝ} (hc : 0 ≤ c) (hC : 0 < C) (hr : 0 ≤ r)
    (hl : ∀ i, c ≤ mean μ (X i)) (hu : ∀ i, mean μ (fun w => (X i w)^2) ≤ C)
    (enough : 1 ≤ r * (Fintype.card ι * c / 2))
    (cap : ∀ w j, j ∈ s w → v w j ≤ 1)
    (trace : ∀ w, r * stack X w ≤ ∑ j ∈ s w, v w j) :
    c^2/(4*C) ≤ μ.mass (success v s) := by
  refine (stack_large μ X hc hC hl hu).trans
    (sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => μ.nn w))
  intro w hw
  have he := (mem_filter.mp hw).2
  have ht := enough.trans ((mul_le_mul_of_nonneg_left he hr).trans (trace w))
  unfold success
  exact mem_filter.mpr ⟨mem_univ _, packet_ok (v w) (s w) (cap w) ht⟩

end DiagonalOverlap
