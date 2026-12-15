import BilinearTails.Flag

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

/-- Evaluating all linear combinations simultaneously gives a
coordinate-free model of the tensor product of a column with a site. -/
def atColumn (x : X) : V →ₗ[K] (Dual K X →ₗ[K] V) where
  toFun y := (LinearMap.applyₗ x).smulRight y
  map_add' y z := by ext f; exact smul_add (f x) y z
  map_smul' a y := by ext f; exact smul_comm (f x) a y

lemma column_apply (x : X) (y : V) (f : Dual K X) : atColumn x y f = f x • y := rfl

abbrev sumSites (U : ι → Submodule K V) (S : Finset ι) := ⨆ i ∈ S, U i

abbrev reading (v : ι → X) (U : ι → Submodule K V) (S : Finset ι) :=
  sumSites (fun i => (U i).map (atColumn (v i))) S

variable {S J : Finset ι}

lemma earlier (v : ι → X) (U : ι → Submodule K V) (f : Dual K X) (h : J ⊆ S)
    (h0 : ∀ i ∈ J, f (v i) = 0) :
    reading v U J ≤ reading v U S ⊓ LinearMap.ker (LinearMap.applyₗ f) := by
  refine le_inf (iSup₂_mono' fun i hi => ⟨i,h hi,le_rfl⟩)
    (iSup₂_le fun i hi => ?_)
  rintro _ ⟨y,_,rfl⟩
  change atColumn (v i) y f = 0
  rw [column_apply,h0 i hi,zero_smul]

lemma layer (v : ι → X) (U : ι → Submodule K V) (f : Dual K X)
    (h1 : ∀ i ∈ S \ J, f (v i) ≠ 0) :
    sumSites U (S \ J) ≤ (reading v U S).map (LinearMap.applyₗ f) := by
  refine iSup₂_le fun i hi y hy => ?_
  have ha := h1 i hi
  let z := (f (v i))⁻¹ • y
  refine ⟨atColumn (v i) z,?_,?_⟩
  · exact (le_iSup₂ (f:=fun i (_:i ∈ S) => (U i).map (atColumn (v i))) i
      (mem_sdiff.mp hi).1) ⟨z,(U i).smul_mem _ hy,rfl⟩
  change atColumn (v i) z f = y
  rw [column_apply, show z = _ from rfl,smul_inv_smul₀ ha]

theorem grow [FiniteDimensional K V] [FiniteDimensional K X]
    (v : ι → X) (U : ι → Submodule K V) (f : Dual K X) (h : J ⊆ S)
    (h0 : ∀ i ∈ J, f (v i) = 0)
    (h1 : ∀ i ∈ S \ J, f (v i) ≠ 0) :
    finrank K (sumSites U (S \ J)) + finrank K (reading v U J) ≤
      finrank K (reading v U S) := by
  rw [← FactorialThreshold.image_cost (LinearMap.applyₗ f) (reading v U S)]
  exact Nat.add_le_add (Submodule.finrank_mono (layer v U f h1))
    (Submodule.finrank_mono (earlier v U f h h0))

end BilinearTails
end
