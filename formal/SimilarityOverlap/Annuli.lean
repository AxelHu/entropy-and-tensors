import SimilarityOverlap.ScaleCount

/-! Bound the number of occupied dyadic annuli without a minimum separation assumption. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Scales
variable {v : ℤ → ℝ} {S : Finset ℤ}

def Occupied (v : ℤ → ℝ) (S : Finset ℤ) :=
  ∀ i ∈ S, (2:ℝ)^(-i-1) < v i ∧ v i ≤ (2:ℝ)^(-i)

lemma Occupied.parity (h : Occupied v S) {T : Finset ℤ} (ht : T ⊆ S)
    (hp : ∀ i ∈ T, ∀ j ∈ T, i%2 = j%2) : Lacunary v T := by
  refine ⟨fun i hi => (zpow_pos (by norm_num : (0:ℝ)<2) _).trans (h _ (ht hi)).1,?_⟩
  intro i hi j hj hij
  have hh := hp _ hi _ hj
  have hg : 1 + -j ≤ -i-1 := by omega
  refine (mul_le_mul_of_nonneg_left (h _ (ht hj)).2 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have he := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hg
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at he
  exact he.trans (h _ (ht hi)).1.le

theorem occupied_bound {I : Type*} [Fintype I] {H M L : ℕ} (A : Table v S I H)
    (h : Occupied v S) (hm : S.card ≤ 2^M) (hl : H ≤ 2^L) :
    S.card ≤ 2 * ((M+L+2) * Fintype.card I) := by
  have h1 := h.parity (filter_subset (fun i => i%2 = 0) S)
    (fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have h2 := h.parity (filter_subset (fun i => ¬ i%2 = 0) S)
    (fun _ hi _ hj => by have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega)
  have ha := (A.restrict (filter_subset _ _)).bound_card h1
    ((card_filter_le _ _).trans hm) hl
  have hb := (A.restrict (filter_subset _ _)).bound_card h2
    ((card_filter_le _ _).trans hm) hl
  have hh := card_filter_add_card_filter_not (s := S) (fun i => i%2 = 0)
  omega


end Scales

end SimilarityOverlap
