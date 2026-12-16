import PowerCrust.Projection

/-! Small gaps in the one-dimensional observable. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

lemma missing {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ t ∉ Q '' K := by
  classical
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε/8 by positivity) pl
  by_contra! h
  let d : ℝ := 4*(1/8:ℝ)^n
  have hd : 0 < d := by unfold d; positivity
  let f : ℕ → ℝ := fun i => (i+1:ℝ)*d
  have hmono : StrictMono f := by
    intro i j hij
    have e : (i:ℝ) < j := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_right (by linarith) hd
  let P := (range (2^n+1)).image f
  have hs : ∀ t ∈ P, ∃ z ∈ K, Q z = t := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hu : (i:ℝ) ≤ (2:ℝ)^n := by
      have := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact_mod_cast this
    have hi' : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hle : f i < ε := calc
      _ ≤ (2*2^n:ℝ)*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = 8*p^n := by
        dsimp [d]
        rw [show p = (2:ℝ)*(1/8) by norm_num [p],mul_pow]
        ring
      _ < _ := by linarith
    exact h (f i) (by dsimp [f]; positivity) hle
  have hb : ∀ i j : ℕ, i < j → 2*(1/8)^n < |f i-f j| := by
    intro i j hij
    have hj : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hg : d ≤ f j-f i := by dsimp [f];nlinarith
    rw [abs_sub_comm]
    have ht : 2*(1/8)^n < d := by dsimp [d] at *;linarith
    exact ht.trans_le (hg.trans (le_abs_self _))
  have hl : P.card ≤ 2^n := by
    apply packing n Q 2 (by norm_num) Qlip P hs
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rcases lt_or_gt_of_ne (fun e : i = j => hxy (congrArg f e)) with e|e
    · exact hb i j e
    rw [abs_sub_comm];exact hb j i e
  unfold P at hl
  rw [card_image_of_injective _ hmono.injective,card_range] at hl
  exact (Nat.not_succ_le_self _) hl

lemma gap {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ ε ∧ ∀ z ∈ K, Q z ≤ a ∨ b ≤ Q z := by
  obtain ⟨t,ht,he,hm⟩ := missing hε
  have hQ : Continuous Q := by
    suffices LipschitzWith 2 Q from this.continuous
    exact LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq]
      simpa using Qlip x y
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp
    (K_compact.image hQ).isClosed.isOpen_compl t hm
  refine ⟨max (t/2) (t-δ),t,lt_max_of_lt_left (by positivity),max_lt (by linarith)
    (by linarith),he.le,?_⟩
  intro z hz
  by_cases e : t ≤ Q z
  · exact Or.inr e
  apply Or.inl
  apply le_max_of_le_right
  by_contra! he'
  have hin : Q z ∈ Metric.ball t δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact h hin ⟨z,hz,rfl⟩
end

end PowerCrust
