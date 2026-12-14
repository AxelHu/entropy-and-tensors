import LayerTree.Extension

/-! A rank-sensitive triangular enlargement for arbitrary abelian inputs. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion BiasCompression Filter
noncomputable section
universe w j v
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  {W : Type w} [AddCommGroup W] {p d e t m n : ℕ}
  {T : MultilinearMap ℤ X W} {U K : ∀ i, Submodule ℤ (X i)}
  {x y : ∀ i, X i} {S : Finset ι} {i : ι}
  {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem all_rank (U : ∀ i, Submodule ℤ (X i)) [∀ i, Finite (X i ⧸ U i)]
    (c : Controlled m U) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, Finite (X i ⧸ K i)) ∧
      (∀ i, vol (X i ⧸ K i) ≤ (1+tri m) * vol (X i ⧸ U i)) ∧
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W), Vanishes T U →
        T ∈ Slices W (fun i => (K i).mkQ) := by
  have base (i) : Sized (U i) (vol (X i ⧸ U i)) := Sized.of_finite le_rfl
  obtain ⟨K,ku,ck,e⟩ := unrestricted.{w} base c
  letI f : ∀ i, Finite (X i ⧸ K i) := fun i => Sized.finite (ck i)
  refine ⟨K,ku,f,fun i => Sized.bound (ck i),?_⟩
  intro W _ T hz
  letI : ∀ i, Module.Finite ℤ (X i ⧸ K i) := fun i => Module.Finite.of_finite
  letI : ∀ i, Module.FinitePresentation ℤ (X i ⧸ K i) := fun i =>
    Module.finitePresentation_of_finite ℤ _
  apply (arithmetical_layer_criterion arithmetic_int _ (fun i => (K i).mkQ_surjective) T).mp
  intro a x hx
  exact (absolute a _).mpr (e T hz _ x (fun i => (qtest _).mp ((absolute a _).mp (hx i))))

theorem all_cyclic (U : ∀ i, Submodule ℤ (X i)) [∀ i, Finite (X i ⧸ U i)]
    [∀ i, IsAddCyclic (X i ⧸ U i)] :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, Finite (X i ⧸ K i)) ∧
      (∀ i, vol (X i ⧸ K i) ≤ (1+tri (Fintype.card ι)) * vol (X i ⧸ U i)) ∧
      ∀ {W : Type w} [AddCommGroup W] (T : MultilinearMap ℤ X W), Vanishes T U →
        T ∈ Slices W (fun i => (K i).mkQ) := by
  refine all_rank U ?_
  intro p hp
  exact ⟨fun _ => 1,by simp,fun i => Narrow.cyclic hp (U i)⟩

#print axioms all_rank
#print axioms all_cyclic

end
end LayerTree
