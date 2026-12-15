import DiagonalOverlap.Mean
import Mathlib.Algebra.Module.Submodule.Basic

/-! Invariant subspaces for arbitrary separated lists of diagonal multipliers. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {ι A K : Type*} [Field K] [DecidableEq ι]
  (r : A → ι → K) (S : Submodule K (ι → K))

omit [DecidableEq ι] in
lemma kill_others (sep : ∀ i j, i ≠ j → ∃ a, r a i ≠ r a j)
    (stable : ∀ a, ∀ x ∈ S, (fun i => r a i * x i) ∈ S)
    {x : ι → K} (hx : x ∈ S) (i : ι) (s : Finset ι) (hi : i ∉ s) :
    ∃ y ∈ S, y i = x i ∧ ∀ j ∈ s, y j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, rfl, by simp⟩
  | @insert j s _ ih =>
    simp only [mem_insert, not_or] at hi
    obtain ⟨y, hy, he, hz⟩ := ih hi.2
    obtain ⟨a, ha⟩ := sep i j hi.1
    have h := S.smul_mem (r a i - r a j)⁻¹
      (S.sub_mem (stable a y hy) (S.smul_mem (r a j) hy))
    refine ⟨_, h, ?_, ?_⟩
    · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← sub_mul]
      rw [inv_mul_cancel_left₀ (sub_ne_zero.mpr ha), he]
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · simp
      · simp [hz k hk]

variable [Fintype ι]

theorem coordinate_part (sep : ∀ i j, i ≠ j → ∃ a, r a i ≠ r a j)
    (stable : ∀ a, ∀ x ∈ S, (fun i => r a i * x i) ∈ S)
    {x : ι → K} (hx : x ∈ S) (i : ι) : Pi.single i (x i) ∈ S := by
  obtain ⟨y, hy, he, hz⟩ := kill_others r S sep stable hx i (univ.erase i) (notMem_erase _ _)
  have h : y = Pi.single i (x i) := by
    ext j
    rw [Pi.single_apply]
    split
    · subst j; exact he
    · exact hz j (mem_erase.mpr ⟨by assumption, mem_univ _⟩)
  exact h ▸ hy

theorem invariant_coordinate (sep : ∀ i j, i ≠ j → ∃ a, r a i ≠ r a j)
    (stable : ∀ a, ∀ x ∈ S, (fun i => r a i * x i) ∈ S) :
    ∃ J : Finset ι, ∀ x, x ∈ S ↔ ∀ i ∉ J, x i = 0 := by
  let J := univ.filter fun i => (Pi.single i (1 : K) : ι → K) ∈ S
  refine ⟨J, fun x => ⟨?_,?_⟩⟩
  · intro hx i hi
    by_contra hn
    have ht := S.smul_mem (x i)⁻¹ (coordinate_part r S sep stable hx i)
    have eq : (x i)⁻¹ • (Pi.single i (x i) : ι → K) = (Pi.single i (1 : K) : ι → K) := by
      ext j
      by_cases h : j = i <;> simp [Pi.single_apply, h, hn]
    exact hi (mem_filter.mpr ⟨mem_univ _, eq ▸ ht⟩)
  · intro hx
    have he : (∑ i, x i • (Pi.single i (1 : K) : ι → K)) = x := by
      ext j
      simp [sum_apply, Pi.single_apply, mul_ite]
    rw [← he]
    refine S.sum_mem fun i _ => ?_
    by_cases hi : i ∈ J
    · exact S.smul_mem _ (mem_filter.mp hi).2
    · simp [hx i hi]

end DiagonalOverlap
