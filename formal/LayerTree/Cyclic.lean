import LayerTree.Greedy

/-! One common staircase for a tuple of different observed groups. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (X i)] {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}

lemma Policy.decompose (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (r : Policy.{w} p U K Finset.univ 0) (hz : Vanishes T U) :
    T ∈ Slices W (fun i => (K i).mkQ) := by
  letI : ∀ i, Finite (X i ⧸ K i) := fun i => Finite.of_surjective _ (K i).mkQ_surjective
  letI : ∀ i, Module.Finite ℤ (X i ⧸ K i) := fun i => Module.Finite.of_finite
  letI : ∀ i, Module.FinitePresentation ℤ (X i ⧸ K i) := fun i =>
    Module.finitePresentation_of_finite ℤ _
  apply (arithmetical_layer_criterion arithmetic_int _ (fun i => (K i).mkQ_surjective) T).mp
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
  have f := r.2 T y t (Nat.zero_le t) re (fun i _ => coeff hp (hX i) h₀ (h i))
  rw [mul_comm,mul_smul,f,smul_zero]

theorem flat (hp : p.Prime) (hX : ∀ i, Primary p (X i)) {a : ι → ℕ → ℕ}
    (profile : ∀ i d, Peaks p (release p d (U i)) {a i d})
    (budget : ∀ i d, (a i d:ℝ)*dropP p (U i) ≤ cod p (U i)) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, cod p (K i) ≤ (1+tri (Fintype.card ι))*cod p (U i)) ∧
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W), Vanishes T U →
        T ∈ Slices W (fun i => (K i).mkQ) := by
  obtain ⟨K,h,_,c,r⟩ := greedy.{w} hp hX profile budget (S:=Finset.univ)
    (d:=0) (n:=0) (by simp)
  refine ⟨K,h,?_,?_⟩
  · intro i
    have b := c i (Finset.mem_univ i)
    rw [zero_add,Finset.card_univ,show tri 0 = 0 by simp [tri]] at b
    linarith
  intro W _ T hz
  exact Policy.decompose hp hX r hz

theorem cyclic (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (U : ∀ i, Submodule ℤ (X i)) [∀ i, IsAddCyclic (X i ⧸ U i)] :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, cod p (K i) ≤ (1+tri (Fintype.card ι))*cod p (U i)) ∧
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W), Vanishes T U →
        T ∈ Slices W (fun i => (K i).mkQ) := by
  choose a h using fun i => cyclic_profile hp (hX i) (U i)
  refine flat hp hX (a:=a) (fun i d => (h i d).1) ?_
  intro i d
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (cyclic_rank hp (U i))).trans (h i d).2

#print axioms flat
#print axioms cyclic

end
end LayerTree
