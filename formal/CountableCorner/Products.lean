import CountableCorner.Countable
import LayerCriterion.Diagonal
import Mathlib.LinearAlgebra.Basis.Prod

/-! Finite products of countably presented labels. -/
namespace CountableCorner
open Submodule Finset LayerCriterion
noncomputable section
universe u
variable {R X : Type u} [CommRing R] [AddCommGroup X] [Module R X]
  {ι : Type} [Finite ι] {A : ι → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

lemma cg_pi (M : ι → Submodule R X) (h : ∀ i, CG (M i)) :
    CG (Submodule.pi Set.univ M) := by
  classical
  letI := Fintype.ofFinite ι
  choose c hc using h
  let L := fun i => LinearMap.single R (fun _ : ι => X) i
  let S := ⋃ i, L i '' Set.range (c i)
  have k : S.Countable := Set.countable_iUnion fun i => (Set.countable_range _).image _
  suffices span R S = Submodule.pi Set.univ M by rw [←this];exact cg_span k
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    intro j _
    by_cases e : j = i
    · subst j
      change L i y i ∈ M i
      rw [←hc];simpa [L] using (subset_span hy : y ∈ span R (Set.range (c i)))
    simp [L,e]
  intro x hx
  have w : ∑ i, L i (x i) = x := by
    ext j
    simp [L, Finset.sum_apply,Pi.single_apply]
  rw [←w]
  apply Submodule.sum_mem
  intro i _
  have l : M i ≤ (span R S).comap (L i) := by
    rw [←hc]
    apply Submodule.span_le.mpr
    intro y hy
    exact subset_span (Set.mem_iUnion.mpr ⟨i,y,hy,rfl⟩)
  exact l (hx i (Set.mem_univ _))

lemma cp_pi (h : ∀ i, CP R (A i)) : CP R (∀ i, A i) := by
  classical
  letI := Fintype.ofFinite ι
  choose π s k using h
  have u : CG (⊤ : Submodule R (ι → Seq R)) := by
    have l := cg_pi (fun _ : ι => (⊤ : Submodule R (Seq R))) (fun _ => seq_cg _)
    rwa [show Submodule.pi Set.univ (fun _ : ι => (⊤ : Submodule R (Seq R))) = ⊤ by
      exact eq_top_iff.mpr fun x _ i _ => trivial] at l
  have q := cg_pi (fun i => (π i).ker) k
  have e : (common π).ker = Submodule.pi Set.univ (fun i => (π i).ker) := by
    ext x
    exact ⟨fun hx i _ => congrFun (show common π x = 0 from hx) i,
      fun hx => funext fun i => hx i (Set.mem_univ i)⟩
  exact present u (common π) (onto π s) (e ▸ q)

end
end CountableCorner
