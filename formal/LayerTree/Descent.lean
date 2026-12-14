import LayerTree.Route

/-! Traverse the tree after testing the labels at any common power.
The unreleased part of a branch supplies precisely the missing digits. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

variable [DecidableEq ι]

omit [Fintype ι] in
lemma travel (hp : p.Prime) (hX : ∀ i, Primary p (X i)) (r : Route p U K S d)
    (ready : Ready T U p d S x) (test : ∀ i ∈ S, p^t • x i ∈ K i) :
    p^(max t d) • T x = 0 := by
  induction r generalizing x with
  | nil d =>
    have h := ready x (by simp) (by simp)
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' (le_max_right t d)
    rw [hl,pow_add,mul_smul,h,smul_zero]
  | @cons i S d hi L cut peaks skip move ih₀ ih =>
    have test' (y : X i) : ∀ j ∈ S, p^t • update x i y j ∈ K j := by
      intro j hj
      rw [update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]
      exact test _ (Finset.mem_insert_of_mem hj)
    let f := T.toLinearMap x i
    let H := (p^(max t d) • f).ker
    have h₀ : release p d (U i) ≤ H := by
      intro y hy
      have a := ready.step (e:=0) hi (y:=y) (by simpa using hy)
      rw [add_zero] at a
      exact ih₀ a (test' y)
    have h₁ : depth p (t-d) (release p d (U i)) ≤ H := by
      refine from_peaks hp (hX i) peaks h₀ ?_
      intro l hl y hy
      have h := ih l hl (ready.step hi (e:=l) (y:=y) hy) (test' y)
      change p^(max t d) • f (p^(l-(t-d)) • y) = 0
      rw [map_nsmul,←mul_smul,←pow_add,
        show max t d+(l-(t-d))=max t (d+l) by omega]
      exact h
    have h₂ : x i ∈ depth p t (K i) := test _ (Finset.mem_insert_self i S)
    have h₃ : x i ∈ depth p (t-d) (release p d (U i)) := by
      apply depth_mono cut
      rw [←depth_add];exact depth_incr (K i) (by omega) h₂
    have h₄ : p^(max t d) • T (update x i (x i)) = 0 := h₁ h₃
    rwa [update_eq_self] at h₄

lemma routed_layers (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (r : Route p U K Finset.univ 0) (hz : Vanishes T U) :
    Layer (fun i => (K i).mkQ) T := by
  intro a y hy
  apply (absolute a _).mpr
  have h : ∀ i, a.natAbs • (K i).mkQ (y i) = 0 := fun i => (absolute a _).mp (hy i)
  by_cases ha : a.natAbs = 0
  · simp [ha]
  obtain ⟨t,b,h₀,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha p hp.ne_one
  rw [e] at h ⊢
  have re : Ready T U p 0 Finset.univ y := by
    intro z h₁ _
    simpa using hz z (fun i => h₁ i (Finset.mem_univ i))
  have f := travel hp hX r re (t:=t) (fun i _ => coeff hp (hX i) h₀ (h i))
  rw [max_eq_left (Nat.zero_le t)] at f
  rw [mul_comm,mul_smul,f,smul_zero]

lemma routed_slices (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (r : Route p U K Finset.univ 0) (hz : Vanishes T U) :
    T ∈ Slices W (fun i => (K i).mkQ) := by
  letI : ∀ i, Finite (X i ⧸ K i) := fun i => Finite.of_surjective _ (K i).mkQ_surjective
  letI : ∀ i, Module.Finite ℤ (X i ⧸ K i) := fun i => Module.Finite.of_finite
  letI : ∀ i, Module.FinitePresentation ℤ (X i ⧸ K i) := fun i =>
    Module.finitePresentation_of_finite ℤ _
  exact (arithmetical_layer_criterion arithmetic_int _ (fun i => (K i).mkQ_surjective) T).mp
    (routed_layers hp hX r hz)

#print axioms routed_slices

end
end LayerTree
