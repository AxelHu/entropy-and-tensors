import Mathlib.Analysis.Normed.Module.Basic

/-! Preserving a finite family of strict row bounds while removing multiplicities. -/
open Finset Function Filter Topology
noncomputable section
namespace VertexPairs
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

private theorem move (P : ι → E) {ε : ℝ} (hε : 0 < ε) (s : Finset ι) :
    ∃ Q : ι → E, Set.InjOn Q s ∧ ∀ i ∈ s, dist (Q i) (P i) < ε := by
  classical
  haveI := Module.punctured_nhds_neBot ℝ E
  induction s using Finset.induction_on with
  | empty => exact ⟨P,by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Q,hQ,hnear⟩ := ih
    obtain ⟨x,hx,hn⟩ := (infinite_of_mem_nhds (P a)
      (Metric.ball_mem_nhds (P a) hε)).exists_notMem_finset (s.image Q)
    have he (i) (hi : i ∈ s) : update Q a x i = Q i := update_of_ne
      (show i ≠ a by rintro rfl;exact ha hi) x Q
    refine ⟨update Q a x, ?_, ?_⟩
    · rw [coe_insert,Set.injOn_insert (show a ∉ (s : Set ι) from ha)]
      refine ⟨fun i hi j hj h => hQ hi hj ?_, ?_⟩
      · rwa [he i hi,he j hj] at h
      rintro ⟨i,hi,h⟩
      rw [he i hi,update_self] at h
      exact hn (mem_image.mpr ⟨i,hi,h⟩)
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · rw [update_self];exact hx
    rw [he i h];exact hnear i h

variable [Fintype ι]
theorem perturb_along {β : Type*} [Finite β] (r : β → ι → ι) (P : ι → E) {a b : ℝ}
    (h : ∀ j (σ : β), a * (∑ i, dist (P i) (P (r σ i))) <
         b * (∑ i, dist (P i) (P j))) :
    ∃ Q : ι → E, Injective Q ∧ ∀ j (σ : β), a * (∑ i, dist (Q i) (Q (r σ i))) <
         b * (∑ i, dist (Q i) (Q j)) := by
  have hgood : ∀ᶠ Q in 𝓝 P, ∀ j (σ : β), a * (∑ i, dist (Q i) (Q (r σ i))) <
         b * (∑ i, dist (Q i) (Q j)) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun σ => ?_
    exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (h j σ)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hgood
  obtain ⟨Q,hQ,hnear⟩ := move P hε univ
  refine ⟨Q,fun _ _ => hQ (mem_univ _) (mem_univ _),hsub ?_⟩
  exact (dist_pi_lt_iff hε).mpr (fun i => hnear i (mem_univ i))

theorem perturb (P : ι → E) {a b : ℝ}
    (h : ∀ j (σ : ι → ι), a * (∑ i, dist (P i) (P (σ i))) <
         b * (∑ i, dist (P i) (P j))) :
    ∃ Q : ι → E, Injective Q ∧ ∀ j (σ : ι → ι), a * (∑ i, dist (Q i) (Q (σ i))) <
         b * (∑ i, dist (Q i) (Q j)) := perturb_along id P h

end VertexPairs
