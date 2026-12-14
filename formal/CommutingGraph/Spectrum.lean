import CommutingGraph.Radical
import CommutingGraph.Projection

/-! Exact spectral error and the extraction of one small-index radical. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {K N : Subgroup H}

lemma pair_total (h : Two K) (χ : Tone ⁅K,K⁆) :
    (∑ x ∈ cells K, ∑ y ∈ cells K, note χ ⁅x,y⁆) =
      (size (radical h (silent χ)) : ℂ) * size K := by
  have he : (cells K).filter (fun x => x ∈ radical h (silent χ)) =
      cells (radical h (silent χ)) := by
    ext x
    simp only [Finset.mem_filter,cells_mem]
    exact and_iff_right_of_imp (fun hx => radical_le _ _ hx)
  rw [Finset.sum_congr rfl (fun x hx => pair_sum h χ (cells_mem.mp hx)),←Finset.sum_filter,
    he,Finset.sum_const,nsmul_eq_mul]
  simp only [size,Complex.ofReal_natCast]

def contribution (h : Two K) (N : Subgroup H) (χ : Tone ⁅K,K⁆) : ℝ :=
  if N ≤ silent χ then 0 else size (radical h (silent χ)) / size K

theorem spectral (h : Two K) (hn : N ≤ ⁅K,K⁆) :
    letI : IsMulCommutative ↥⁅K,K⁆ := derived_comm h
    normed N K K = 𝔼 χ, contribution h N χ := by
  letI : IsMulCommutative ↥⁅K,K⁆ := derived_comm h
  apply Complex.ofReal_inj.mp
  have hp : (raw N K K:ℂ) = 𝔼 χ : Tone ⁅K,K⁆, ∑ x ∈ cells K, ∑ y ∈ cells K,
      if N ≤ silent χ then 0 else note χ ⁅x,y⁆ := by
    simp only [raw,errorRow,Complex.ofReal_sum,Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
      projection hn (pair_mem (cells_mem.mp hx) (cells_mem.mp hy))
  rw [normed,Complex.ofReal_div,Complex.ofReal_div,hp,Finset.expect_div,Finset.expect_div,
    Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun χ _ => ?_
  unfold contribution
  by_cases ht : N ≤ silent χ
  · simp [ht]
  simp only [ht,if_false,pair_total h,Complex.ofReal_div]
  rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (size_pos K).ne')]

theorem extract (h : Two K) (hn : N ≤ ⁅K,K⁆) {δ : ℝ} (hd : 0 ≤ δ)
    (he : δ < normed N K K) : ∃ R ≤ K, δ * size K < size R ∧ ¬N ≤ ⁅R,K⁆ := by
  letI : IsMulCommutative ↥⁅K,K⁆ := derived_comm h
  rw [spectral h hn] at he
  obtain ⟨χ,_,hm⟩ := Finset.exists_lt_of_lt_expect Finset.univ_nonempty he
  refine ⟨radical h (silent χ),radical_le _ _,?_⟩
  unfold contribution at hm
  split at hm
  · exact absurd hm (not_lt.mpr hd)
  next ht =>
    exact ⟨(lt_div_iff₀ (size_pos _)).mp hm, fun hw => ht (hw.trans (radical_test h _))⟩

end CommutingGraph
