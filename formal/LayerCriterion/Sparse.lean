import LayerCriterion.Support
import Mathlib.LinearAlgebra.Pi

/-! A map factoring through a free module cannot see the uncountable
diagonal, up to a controlled scalar loss. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

abbrev FreeOn (R I : Type*) [CommRing R] := Space R I →₀ R

def project : FreeOn R I →ₗ[R] Space R I := Finsupp.linearCombination R id

lemma projection_onto : Surjective (project : FreeOn R I →ₗ[R] Space R I) := by
  intro z
  exact ⟨Finsupp.single z 1,by simp [project]⟩

def read (i : I) : FreeOn R I →ₗ[R] R :=
  (LinearMap.proj i).comp ((countable R I).subtype.comp project)

lemma sparse {t : ℕ → R} (ht : Shrinking t)
    (g : Space R I →ₗ[R] FreeOn R I) :
    ∃ n : ℕ, ∃ E : Set I, E.Countable ∧ ∀ i ∉ E, ∀ m : ℕ,
      t m ∣ t n * read i (g (unit R i)) := by
  classical
  obtain ⟨n,F,hf⟩ := bounded ht g
  let E := ⋃ x ∈ (F : Set (Space R I)), support x.val
  refine ⟨n,E,F.countable_toSet.biUnion (fun x _ => x.property),?_⟩
  intro i hi m
  let w := g (unit R i)
  change t m ∣ t n * (Finsupp.linearCombination R id w).val i
  rw [Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [Submodule.coe_sum,Finset.sum_apply,Finset.mul_sum]
  apply Finset.dvd_sum
  intro x _
  change t m ∣ t n * (w x * x.val i)
  rw [← mul_assoc]
  by_cases e : x ∈ F
  · have z : x.val i = 0 := by
      by_contra k
      exact hi (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨e,k⟩⟩)
    rw [z,mul_zero];exact dvd_zero _
  exact dvd_mul_of_dvd_left (hf i x e m) _

end
end LayerCriterion.Chase
