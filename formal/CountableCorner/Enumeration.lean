import CountableCorner.Decompose
import CountableCorner.Chart

/-! Countable coordinates, with uniformly explicit annihilator powers. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

lemma select (cg : CG (⊤ : Submodule R A)) {s : Set A} (all : span R s = ⊤) :
    ∃ t : Set A, t.Countable ∧ t ⊆ s ∧ span R t = ⊤ := by
  obtain ⟨c,hc⟩ := cg
  choose u k l using fun i => Submodule.mem_span_finite_of_mem_span
    (show c i ∈ span R s by rw [all];trivial)
  refine ⟨⋃ i, (u i : Set A),Set.countable_iUnion fun _ => (Finset.finite_toSet _).countable,
    Set.iUnion_subset k,eq_top_iff.mpr ?_⟩
  rw [←hc]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact span_mono (Set.subset_iUnion _ i) (l i)

lemma enumerate (cg : CG (⊤ : Submodule R A)) {s : Set A}
    (u : Apart R s) (all : span R s = ⊤) :
    ∃ v : ℕ → A, Chart (1:R) v := by
  classical
  obtain ⟨t,count,ts,k⟩ := select cg all
  letI := count.to_subtype
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat t
  let v := Function.extend f Subtype.val (fun _ => (0:A))
  have l (a : t) : v (f a) = a.val := hf.extend_apply _ _ _
  have w : span R (Set.range v) = ⊤ := by
    apply eq_top_iff.mpr
    rw [←k]
    exact span_mono fun x hx => ⟨f ⟨x,hx⟩,l _⟩
  refine ⟨v,fun i => one_smul _ _,fun _ => by rw [w];trivial,?_⟩
  intro c h i
  by_cases b : ∃ a, f a = i
  · obtain ⟨a,rfl⟩ := b
    rw [l]
    apply u a.val (ts a.property)
    by_cases g : f a ∈ c.support
    · rw [Finsupp.linearCombination_apply,Finsupp.sum,←Finset.add_sum_erase _ _ g,l,
        add_eq_zero_iff_eq_neg] at h
      rw [h]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro j hj
      apply Submodule.smul_mem
      by_cases t' : ∃ b, f b = j
      · obtain ⟨b,rfl⟩ := t'
        rw [l]
        exact subset_span ⟨ts b.property,fun z => (mem_erase.mp hj).1
          (congrArg f (Subtype.ext (show b.val = a.val from z)))⟩
      rw [show v j = 0 from Function.extend_apply' _ _ j t']
      exact zero_mem _
    rw [Finsupp.notMem_support_iff.mp g,zero_smul]
    exact zero_mem _
  rw [show v i = 0 from Function.extend_apply' _ _ i b,smul_zero]

lemma Axis.length (h : Axis m p) (q : thin m A) (x : A) :
    ∃ n : ℕ, p^n • x = 0 ∧ ∀ r : R, r • x = 0 → Div m (p^n) r := by
  classical
  obtain ⟨a,u,t,g⟩ := kill_pow h.powers h.prime h.small
  have some : ∃ n : ℕ, p^n • x = 0 := ⟨t,q _ ⟨a,u.1,g⟩ x⟩
  let n := Nat.find some
  refine ⟨n,Nat.find_spec some,fun r hr => ?_⟩
  by_cases z : n = 0
  · rw [z,pow_zero];exact ⟨1,h.prime.one_notMem,one_dvd _⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero z
  rw [hj]
  exact h.ann q (Nat.find_min some (show j < n by omega)) hr

end
end CountableCorner
