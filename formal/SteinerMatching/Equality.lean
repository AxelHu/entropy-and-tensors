import SteinerMatching.Concentric

/-! Equality in the sharp Euclidean matching inequality. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
set_option maxHeartbeats 1600000
local notation "k" => (Fintype.card ι : ℝ)
local notation "d" => (finrank ℝ E : ℝ)

open Dual
variable [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma positive_star (x : ι → E) (h : ∃ i j, x i ≠ x j) (y : E) : 0 < ∑ i, dist (x i) y := by
  obtain ⟨i,j,hij⟩ := h
  have hh (u) : dist (x u) y ≤ ∑ i,dist (x i) y :=
    single_le_sum (f:=fun i => dist (x i) y) (fun _ _ => dist_nonneg) (mem_univ u)
  by_cases hi : x i=y
  · exact (dist_pos.mpr (show x j ≠ y from hi ▸ hij.symm)).trans_le (hh j)
  exact (dist_pos.mpr hi).trans_le (hh i)

theorem equality (x : ι → E) (hd : 3 ≤ finrank ℝ E) (he : Even (Fintype.card ι))
    (h : ∃ i j, x i ≠ x j) :
    (∀ y : E, ∀ σ : Partner ι, factor d*(∑ i,dist (x i) (x (σ.mate i))) ≤
      2*(∑ i, dist (x i) y)) ↔ Regular x := by
  classical
  haveI : Nonempty ι := ⟨h.choose⟩
  have hk₀ := Fintype.card_pos (α:=ι)
  have hk : 2 ≤ Fintype.card ι := by rw [Nat.even_iff] at he;omega
  have hd' : 1 < d := by exact_mod_cast show 1 < finrank ℝ E by omega
  have hf := strict_factor hd'
  constructor
  · intro heq
    obtain ⟨p,a,σ,hσ⟩ := certificate (fun i j => dist (x i) (x j))
      (fun i j => dist_comm _ _) he hk
    have hn (y) := mul_lt_mul_of_pos_right hf (positive_star x h y)
    rcases hk.eq_or_lt with hk|hk
    · obtain ⟨y,hy⟩ := pair_case x hk.symm σ
      have hh := heq y σ
      rw [← hy] at hh
      linarith only [hh,hn y]
    have hp : 0 < factor d := by linarith
    have hc (y) : factor d*expense p ≤ ∑ i, dist (x i) y := by
      linarith only [heq y σ,mul_le_mul_of_nonneg_left hσ hp.le]
    apply rigid_positive x hd he hk a _ hc
    intro i
    by_contra! hi
    have hz := le_antisymm hi (a.nonnegative (fun i j l => dist_triangle _ _ _) hk i)
    have ht := a.at_zero he (fun i => dist_self _) hz
    linarith only [hn (x i),hc (x i),mul_le_mul_of_nonneg_left ht hp.le]
  exact fun hr y σ => regular_lower x (by linarith) hr y σ.mate

end SteinerMatching
