import DiagonalDimension.ExactStrict

/-! Exact natural-scale projection entropy for every finite alphabet of signed diagonal contractions. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

theorem exact_cut (sep : D.Separate) :
    ∃ T ⊆ S, D.s S = D.R T + ∑ i ∈ S \ T, D.chi i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : D.Strict S
    · exact ⟨S,Subset.rfl,by simp [D.strict_exact S sep h]⟩
    unfold Strict at h
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    obtain ⟨T,hT,hc⟩ := ih _ (erase_ssubset hi)
    have hi' : i ∉ T := fun he' => notMem_erase _ _ (hT he')
    have h' : S \ T = insert i (S.erase i \ T) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hi,hi']
      simp [hj]
    refine ⟨T,hT.trans (erase_subset _ _),(D.s_cut S T).antisymm ?_⟩
    rw [h',sum_insert (by simp)]
    rw [hc] at he
    linarith

theorem projection_rate (sep : D.Separate) :
    IsLeast {r : ℝ | ∃ T ⊆ S, r = D.R T + ∑ i ∈ S \ T, D.chi i} (D.s S) := by
  refine ⟨D.exact_cut S sep,?_⟩
  rintro y ⟨T,_,rfl⟩
  exact D.s_cut S T

theorem natural_rate (sep : D.Separate) :
    ∃ r : ℝ, Filter.Tendsto (fun n : ℕ => D.F S n / n) Filter.atTop (nhds r) ∧
      IsLeast {u : ℝ | ∃ T ⊆ S, u = D.R T + ∑ i ∈ S \ T, D.chi i} r :=
  ⟨D.s S,D.F_limit S,D.projection_rate S sep⟩

end DIFS

end DiagonalDimension
