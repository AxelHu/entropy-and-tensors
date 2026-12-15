import AdditiveGrowth.Radius

/-! A uniformly large child far from many points of the parent. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma light_ball [FiniteDimensional ℝ E] {u : ℝ} (hu : 0 < u) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Finset E) (z : E) (r : ℝ), 0 < r →
        #A < 2 * #(near A z r) →
        ∃ C ⊆ A, C.Nonempty ∧ #A ≤ N * #C ∧
          ∀ a ∈ C, ∀ b ∈ C, dist a b < u * r := by
  obtain ⟨S,_,hf,hcov⟩ := (isCompact_closedBall (0:E) 1).finite_cover_balls
    (show 0 < u/2 by positivity)
  let U := hf.toFinset
  have cov (x : E) (hx : ‖x‖ ≤ 1) : ∃ s ∈ U, dist x s < u/2 := by
    have h := hcov (show x ∈ Metric.closedBall (0:E) 1 by
      rwa [Metric.mem_closedBall,dist_zero_right])
    obtain ⟨s,hs,h'⟩ := Set.mem_iUnion₂.mp h
    exact ⟨s,hf.mem_toFinset.mpr hs,Metric.mem_ball.mp h'⟩
  obtain ⟨s,hs,_⟩ := cov 0 (by simp)
  have hp : U.Nonempty := ⟨s,hs⟩
  refine ⟨2 * #U,Nat.mul_pos (by decide) (card_pos.mpr hp),?_⟩
  intro A z r hr hn
  let F := fun s : E => A.filter (fun x => dist (r⁻¹ • (x-z)) s < u/2)
  have sub : near A z r ⊆ U.biUnion F := by
    intro x hx
    obtain ⟨hx,hxz⟩ := mem_filter.mp hx
    have hb : ‖r⁻¹ • (x-z)‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← dist_eq_norm,
        inv_mul_le_iff₀ hr,mul_one]
      exact hxz
    obtain ⟨t,ht,hxt⟩ := cov _ hb
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hx,hxt⟩⟩
  obtain ⟨p,_,hm⟩ := exists_max_image U (fun t => #(F t)) hp
  have hsum : #(near A z r) ≤ #U * #(F p) := by
    calc
      _ ≤ #(U.biUnion F) := card_le_card sub
      _ ≤ ∑ t ∈ U, #(F t) := card_biUnion_le
      _ ≤ ∑ _ ∈ U, #(F p) := sum_le_sum hm
      _ = _ := by simp
  have hstrong : #A < 2 * #U * #(F p) := by rw [mul_assoc]; omega
  have hfp : (F p).Nonempty := by
    by_contra! h
    rw [h] at hstrong
    simp at hstrong
  refine ⟨F p,filter_subset _ _,hfp,hstrong.le,?_⟩
  intro a ha b hb
  have h := (dist_triangle_right (r⁻¹ • (a-z)) (r⁻¹ • (b-z)) p).trans_lt
    (show dist (r⁻¹ • (a-z)) p + dist (r⁻¹ • (b-z)) p < u by
      linarith [(mem_filter.mp ha).2,(mem_filter.mp hb).2])
  rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),← dist_eq_norm,inv_mul_lt_iff₀ hr] at h
  rwa [mul_comm]

end AdditiveGrowth
