import CommutingGraph.Price
import CommutingGraph.Spectrum

/-! Two sources of large defect, each producing a cheap period refinement. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {K U : Subgroup H} {M : ℕ}

def ready (K U : Subgroup H) (M : ℕ) :=
  thin (core K U) (M:ℝ)⁻¹ ∧ normed ⁅U,K⁆ K K ≤ (M:ℝ)⁻¹

def advance (K U W : Subgroup H) (M : ℕ) :=
  W ≤ U ∧ W.index ≤ U.index * M ∧ 2 * price K W ≤ price K U

lemma central_count (x : H) : ((fixedRow ⊤ x).card:ℝ) = size (centralizer {x}) := by
  have he : fixedRow ⊤ x = cells (centralizer {x}) := by
    ext y
    simp [fixedRow,mem_centralizer_singleton_iff,commutatorElement_eq_one_iff_mul_comm,eq_comm]
  rw [he,size]

lemma outer_step (hm : 0 < M) (he : ¬thin (core K U) (M:ℝ)⁻¹) : ∃ W, advance K U W M := by
  unfold thin at he
  push Not at he
  obtain ⟨x,hx,hr⟩ := he
  rw [central_count] at hr
  let A := centralizer ({x} : Set H)
  have hi : A.index ≤ M := by
    rw [←relIndex_top_right];exact rel_bound hm le_top hr
  refine ⟨U ⊓ A,inf_le_left,Subgroup.index_inf_le.trans (Nat.mul_le_mul_left _ hi),
    price_outer inf_le_left (lt_of_le_not_ge (core_le inf_le_left) ?_)⟩
  intro h
  apply hx
  apply h
  refine (le_sup_right : centralizer (↑(U ⊓ A) : Set H) ≤ core K (U ⊓ A)) ?_
  exact mem_centralizer_iff.mpr fun _ hu => mem_centralizer_singleton_iff.mp hu.2

lemma inner_step (h : Two K) (hu : U ≤ K) (hm : 0 < M)
    (he : (M:ℝ)⁻¹ < normed ⁅U,K⁆ K K) : ∃ W, advance K U W M := by
  obtain ⟨R,hr,hc,hn⟩ := extract h (commutator_mono hu le_rfl) (by positivity) he
  refine ⟨U ⊓ R,inf_le_left,idx_inter hu (rel_bound hm hr hc),price_inner inf_le_left ?_⟩
  exact lt_of_le_not_ge (commutator_mono inf_le_left le_rfl)
    fun hf => hn (hf.trans (commutator_mono inf_le_right le_rfl))

lemma step (h : Two K) (hu : U ≤ K) (hm : 0 < M) :
    ready K U M ∨ ∃ W, advance K U W M := by
  by_cases h₁ : thin (core K U) (M:ℝ)⁻¹
  · exact (le_or_gt (normed ⁅U,K⁆ K K) (M:ℝ)⁻¹).imp (fun h₂ => ⟨h₁,h₂⟩) (inner_step h hu hm)
  exact Or.inr (outer_step hm h₁)

end CommutingGraph
