import GuardedDuality.Blueprint
import GuardedDuality.Bound
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp

/-! # Strictness at the level of infima

Take the limit only on a *fixed finite* ground set. No ability to
convert statistical schemes into perfect schemes is presumed.
-/
namespace GuardedDuality
open SecretForcing Filter Topology
variable {α : Type*} [Fintype α]
    {C : ℝ} {D F : Set α} {f : Point → α} {v : Set α → ℝ} {L : Profile → ℝ}

lemma mmrv_continuous : Continuous mmrv := by
  unfold mmrv; fun_prop

lemma ing_continuous : Continuous ingleton := by
  unfold ingleton; fun_prop

def Gap (C : ℝ) (D : Set α) (v : Set α → ℝ) (L : Profile → ℝ) (F : Set α)
    (f : Point → α) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : Rank α, (∀ S, r.c D S = v S) →
    0 ≤ L (profile (r.contract F) f) → (∀ i, r.h {i} ≤ C + ε) → False

theorem margin (cont : Continuous L)
    (no : ∀ r : Rank α, (∀ S, r.c D S = v S) → (∀ i, r.h {i} ≤ C) →
      L (profile (r.contract F) f) < 0) : Gap C D v L F f := by
  classical
  by_contra h
  unfold Gap at h
  push Not at h
  let δ : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  choose r hr using fun n => h (δ n) (show 0 < δ n by unfold δ; positivity)
  have bound (n : ℕ) :
      (r n).h ∈ Set.Icc (fun _ => 0) (fun _ => Fintype.card α * (C+1)) := by
    constructor
    · intro S
      exact (r n).empty.ge.trans ((r n).mono (Set.empty_subset S))
    intro S
    have u : δ n ≤ 1 := by
      unfold δ
      rw [div_le_iff₀ (by positivity)]
      simp
    have m : ∀ i, (r n).h {i} ≤ C + 1 :=
      fun i => (hr n).2.2.1 i |>.trans (add_le_add le_rfl u)
    have t := union_cap m Finset.univ
    rw [Finset.coe_univ,Finset.card_univ] at t
    exact ((r n).mono (Set.subset_univ S)).trans t
  obtain ⟨h₀,_,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq bound
  have each (S : Set α) : Tendsto (fun n => (r (φ n)).h S) atTop (𝓝 (h₀ S)) :=
    tendsto_pi_nhds.mp lim S
  let z : Rank α :=
    { h := h₀
      empty := tendsto_nhds_unique (each ∅) (by simp [Rank.empty])
      mono := fun A B a => le_of_tendsto_of_tendsto' (each A) (each B)
        (fun n => (r (φ n)).mono a)
      submod := fun A B => le_of_tendsto_of_tendsto'
        ((each (A ∪ B)).add (each (A ∩ B))) ((each A).add (each B))
        (fun n => (r (φ n)).submod A B) }
  have exactV (S) : z.c D S = v S := by
    refine tendsto_nhds_unique ((each (D ∪ S)).sub (each S)) ?_
    change Tendsto (fun n => (r (φ n)).c D S) atTop (𝓝 (v S))
    simp only [fun n => (hr n).1 S]
    exact tendsto_const_nhds
  have exactC (i) : z.h {i} ≤ C := by
    have ds : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have l := le_of_tendsto_of_tendsto' (each {i})
      ((tendsto_const_nhds (x := C)).add (ds.comp hφ.tendsto_atTop))
      (fun n => (hr (φ n)).2.2.1 i)
    simpa [z] using l
  have j : Tendsto (fun n => profile ((r (φ n)).contract F) f) atTop
      (𝓝 (profile (z.contract F) f)) :=
    tendsto_pi_nhds.mpr (fun S => (each (slots f S ∪ F)).sub (each F))
  exact (no z exactV exactC).not_ge
    (ge_of_tendsto (cont.tendsto _ |>.comp j) (.of_forall (fun n => (hr (φ n)).2.1)))

end GuardedDuality
