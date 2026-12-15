import AffineEmbeddings.Direction

/-! A linear isometry has late returns at each fixed vector. No Haar measure is needed. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


variable [FiniteDimensional ℝ E]

lemma spin (U : E ≃ₗᵢ[ℝ] E) (x : E) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, dist (U^[n] x) x < ε := by
  have hm (n : ℕ) : U^[n] x ∈ Metric.closedBall 0 ‖x‖ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    induction n with
    | zero => exact le_rfl
    | succ n ih => rwa [Function.iterate_succ_apply',LinearIsometryEquiv.norm_map]
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall _ _).tendsto_subseq hm
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε he
  let L := M+φ M+N
  have hl : φ M+N ≤ φ L := by
    have h₁ : L ≤ φ L := hφ.id_le L
    omega
  refine ⟨φ L-φ M,by omega,?_⟩
  have hd (n : ℕ) (y : E) : dist (U^[n] y) (U^[n] x) = dist y x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',U.isometry.dist_eq,ih]
  rw [← hd (φ M),← Function.iterate_add_apply,Nat.add_sub_of_le (by omega)]
  exact hM L (by omega) M le_rfl

lemma spin_zero (U : E ≃ₗᵢ[ℝ] E) (x : E) (d : E → ℝ) (hd : Continuous d)
    {r C : ℝ} (hp : 0 ≤ r) (hr : r < 1)
    (h : ∀ n : ℕ, d (U^[n] x) ≤ r^n*C) : d x ≤ 0 := by
  by_contra! hpos
  obtain ⟨ε,he,hδ⟩ := Metric.continuousAt_iff.mp hd.continuousAt _ (half_pos hpos)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hr).mul_const C
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hpos)))
  obtain ⟨n,hn,hx⟩ := spin U x he N
  have h₁ := hδ hx
  rw [Real.dist_eq] at h₁
  have h₂ : r^n*C < d x/2 := hN n hn
  linarith only [(abs_lt.mp h₁).1,h₂,h n]

end AffineEmbeddings
