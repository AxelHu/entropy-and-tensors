import SimilarityDimension.Guarded

/-! Raw dispersion estimate: the probability of membership in a maximal scale matching, summed over all late scales. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real

variable {c C δ ε t : ℝ} {M b : ℕ}

omit [FiniteDimensional ℝ E]
def V (n b : ℕ) (hc : 0 < c) (C : ℝ) (j : ℕ) :=
  D.flashes (D.sensor n b j c C hc)

lemma V_nn (n b : ℕ) (hc : 0 < c) (C : ℝ) (j : ℕ) : 0 ≤ D.V n b hc C j :=
  mean_nn _ fun _ => mark_nn _

lemma V_le (n b : ℕ) (hc : 0 < c) (C : ℝ) (j : ℕ) : D.V n b hc C j ≤ 1 :=
  (mean_mono _ (fun _ => mark_le _)).trans_eq (mean_const _ _)

def stepCount (n b : ℕ) := ⌈D.gap n b⌉₊

lemma step_pos' (n b : ℕ) : 0 < D.stepCount n b :=
  Nat.ceil_pos.mpr (mul_pos (by positivity) D.high_pos)

lemma step_le' (n b : ℕ) (hn : 0 < n) :
    (D.stepCount n b:ℝ) ≤ n * (((b:ℝ)+2)*D.high+1) := by
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he := Nat.ceil_lt_add_one (show 0 ≤ D.gap n b by
    unfold gap; have := D.high_pos; positivity)
  refine he.le.trans ?_
  have hg : ((n:ℝ)+b+1)*D.high ≤ n*((b:ℝ)+2)*D.high :=
    mul_le_mul_of_nonneg_right (by nlinarith) D.high_pos.le
  unfold gap
  linarith

theorem shell (hc : 0 < c) (hε : ε ≤ 1/4) (h : D.SmallJumps M t c (D.outer b C) δ ε)
    (n : ℕ) (S : Finset ℕ)
    (hs : ∀ j ∈ S, D.space M n b (j-t) ∧ exp (t-j)*C ≤ δ) :
    D.floorMass b * (∑ j ∈ S, D.V n b hc C j) ≤ D.stepCount n b * (4*ε) := by
  obtain ⟨B,hB,hb⟩ := D.jump_cover hc h
  let H (j : ℕ) := D.flash b j c C (D.sensor n b j c C hc)
  have hw := D.window_all H (fun j : ℕ => j-t) (fun j => D.floorMass b * D.V n b hc C j)
    (hb.trans hε) S
  rw [mul_sum]
  refine (hw ?_ (D.step_pos' n b) ?_).trans ?_
  · intro j hj
    obtain ⟨ht,hd⟩ := hs j hj
    exact ⟨mul_nonneg (D.floor_pos b).le (D.V_nn _ _ _ _ _),ht,
      D.sensor_contract (D.sensor_spec n b j c C hc).1 hB ht.1 hd⟩
  · intro i j hij
    have he : (i:ℝ)+D.stepCount n b ≤ j := by exact_mod_cast hij
    linarith [show D.gap n b ≤ (D.stepCount n b : ℝ) from Nat.le_ceil _]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end SIFS

end SimilarityDimension
