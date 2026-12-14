import CommutingGraph.Blowdown

/-! All graph tests approach the same finite template along the ultrafilter. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

lemma small_cost (a : ℝ) (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ a * (M:ℝ)⁻¹ < ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (a / ε)
  have hp : 0 < (M:ℝ) := (div_nonneg ha hε.le).trans_lt hM
  refine ⟨M,Nat.cast_pos.mp hp,?_⟩
  rw [←div_eq_mul_inv,div_lt_iff₀ hp,mul_comm]
  exact (div_lt_iff₀ hε).mp hM

variable {I : Type*} {u : Ultrafilter I} {A : I → FG} {b : ℕ}

theorem bounded_limit (hc : ∀ᶠ i in u, (b:ℝ)⁻¹ ≤ commProb (A i).G) (hb : 0 < b) :
    ∃ w : Profile, Tendsto (fun i => (A i).profile) u (𝓝 w) ∧
      (w ∈ proper ∨ ∀ᶠ i in u, (A i).profile = w) := by
  obtain ⟨s,q,K,U,hk,ha⟩ := uniform_search hc hb
  obtain ⟨w,hw⟩ := freeze hk
  refine ⟨w,tendsto_pi_nhds.mpr ?_,?_⟩
  · intro T
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M,hM,he⟩ := small_cost ((T.v:ℝ) + T.e) (by positivity) hε
    filter_upwards [hk,ha M hM,hw] with i hi hr hf
    letI := hi.normal
    obtain ⟨hl,hu,_⟩ := ready_bound hi.two hi.within hr T.hs T.hc
    rw [Real.dist_eq,←hf,FG.profile,retained,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact hu.trans_lt he
  by_cases he : w ∈ proper
  · exact Or.inl he
  right
  filter_upwards [hk,hw] with i hi hf
  letI := hi.normal
  have hn : ⁅U i,K i⁆ ≤ core (K i) (U i) :=
    (commutator_le_right _ _).trans le_core
  have h := quotient_test (core_stable hi.two hi.within) hn
  rw [hf] at h
  exact (h.resolve_left he).symm

lemma small_limit (h : ¬∃ b : ℕ, 0 < b ∧ ∀ᶠ i in u, (b:ℝ)⁻¹ ≤ commProb (A i).G) :
    Tendsto (fun i => (A i).profile) u (𝓝 (0:Profile)) := by
  apply tendsto_pi_nhds.mpr
  intro T
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn,he⟩ := small_cost 1 (by norm_num) hε
  have hc : ¬∀ᶠ i in u, (n:ℝ)⁻¹ ≤ commProb (A i).G := fun ht => h ⟨n,hn,ht⟩
  filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero,abs_of_pos ((A i).positive T)]
  rw [one_mul] at he
  exact (density_le_cp T.he T.hs).trans_lt ((lt_of_not_ge hi).trans he)

theorem joint_limit (u : Ultrafilter I) (A : I → FG) :
    ∃ w : Profile, Tendsto (fun i => (A i).profile) u (𝓝 w) ∧
      (w = 0 ∨ w ∈ proper ∨ ∀ᶠ i in u, (A i).profile = w) := by
  by_cases h : ∃ b : ℕ, 0 < b ∧ ∀ᶠ i in u, (b:ℝ)⁻¹ ≤ commProb (A i).G
  · obtain ⟨b,hb,hc⟩ := h
    obtain ⟨w,hw,hi⟩ := bounded_limit hc hb
    exact ⟨w,hw,Or.inr hi⟩
  exact ⟨0,small_limit h,Or.inl rfl⟩

end CommutingGraph
