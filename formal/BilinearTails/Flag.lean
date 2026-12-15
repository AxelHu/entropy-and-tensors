import BilinearExplosion.Spoke

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

/-- The span of a set of columns. -/
abbrev cols (K : Type) [Field K] [Module K X] (v : ι → X) (S : Finset ι) :=
  Submodule.span K (v '' (S : Set ι))

variable {v' : ι → X} {S : Finset ι}

lemma into_cols {i : ι} (hi : i ∈ S) : v' i ∈ cols K v' S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

/-- Peel off a nonempty layer of columns outside a spanned hyperplane,
without genericity or any lower bound on the size of the field. -/
theorem peel [FiniteDimensional K X] (v : ι → X) (hs : S.Nonempty)
    (hv : ∀ i ∈ S, v i ≠ 0) :
    ∃ J : Finset ι, J ⊂ S ∧ finrank K (cols K v S) ≤ finrank K (cols K v J) + 1 ∧
      ∃ f : Dual K X, (∀ i ∈ J, f (v i) = 0) ∧ ∀ i ∈ S \ J, f (v i) ≠ 0 := by
  let C := cols K v
  let pool := S.powerset.filter fun J => ¬ C S ≤ C J
  have ex : pool.Nonempty := by
    obtain ⟨i,hi⟩ := hs
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun h => ?_⟩⟩
    have h0 : v i ∈ C ∅ := h (into_cols hi)
    exact hv i hi (by simpa [C,cols] using h0)
  obtain ⟨J,hJ,hmax⟩ := exists_max_image pool card ex
  obtain ⟨hjs,hne⟩ := mem_filter.mp hJ
  replace hjs := mem_powerset.mp hjs
  have hsJ : J ⊂ S := ⟨hjs,fun h => hne (Submodule.span_mono
    (Set.image_mono (show (S:Set ι) ⊆ J from h)))⟩
  have ins (i : ι) (hi : i ∈ S \ J) : C S ≤ C (insert i J) := by
    obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
    by_contra h
    have a := hmax (insert i J) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hi hjs),h⟩)
    rw [card_insert_of_notMem hout] at a
    omega
  obtain ⟨i,hi,hout⟩ := (ssubset_iff_of_subset hjs).mp hsJ
  have hin := ins i (mem_sdiff.mpr ⟨hi,hout⟩)
  change cols K v S ≤ cols K v (insert i J) at hin
  have hspl (j : ι) : C (insert j J) = K ∙ v j ⊔ C J := by
    simp only [C,cols,coe_insert,Set.image_insert_eq,Submodule.span_insert]
  rw [show cols K v (insert i J) = _ from hspl i] at hin
  have hvj : v i ∉ C J := fun h => hne
    (hin.trans (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)) le_rfl))
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hvj
  refine ⟨J,hsJ,?_,f,(fun j hj => hker (into_cols hj)),?_⟩
  · have h := Submodule.finrank_mono hin
    have h' := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v i) (C J)
    rw [finrank_span_singleton (hv i hi)] at h'
    change finrank K (C S) ≤ finrank K (C J) + 1
    change finrank K (C S) ≤ _ at h
    omega
  intro j hj h0
  apply hf
  have hin' := ins j hj
  rw [hspl] at hin'
  exact (hin'.trans (sup_le (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (show v j ∈ LinearMap.ker f from h0))) hker)) (into_cols hi)

end BilinearTails
end
