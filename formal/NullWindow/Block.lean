import NullWindow.Selector
import NullWindow.Mask

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {ι : Type} [DecidableEq ι] {s : Finset ι}

lemma loom_action (H : ι → Submodule K V) (s : Finset ι) :
    ∃ P : ι → V →ₗ[K] V, ∀ z ⊆ s, ∀ i ∈ z, ∀ x ∈ H i,
      (LinearMap.id - ∑ j ∈ z, P j : V →ₗ[K] V) x ∈ loom H s := by
  choose P hP _ hR using fun i => selector (H i) ((s.erase i).sup H)
  refine ⟨P,fun z hzs i hi x hx => ?_⟩
  rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply,
    sum_eq_single_of_mem i hi]
  · exact (Finset.le_sup (f := fun j => H j ⊓ (s.erase j).sup H) (hzs hi)) (hR i x hx)
  intro j hj hji
  exact hP j (Finset.le_sup (f := H) (mem_erase.mpr ⟨Ne.symm hji,hzs hi⟩) hx)

/-- k+1 normals in direct sum force full exterior rank. With dependencies,
the subspace of all relations projected into the individual normal spaces
is the only obstruction. -/
theorem full_block (hs : k+1 < s.card) (H : ι → Submodule K V) :
    strip (loom H s) (k+1) ≤ bands (s.image H) (k+1) := by
  obtain ⟨P,hP⟩ := loom_action H s
  intro f hf
  let B := bands (s.image H) (k+1)
  let F (z : Finset ι) := (-1 : K)^z.card •
    pull (LinearMap.id - ∑ i ∈ z, P i : V →ₗ[K] V) (k+1) f
  have h0 : ∑ z ∈ s.powerset, F z = 0 := mask_sum hs P f
  have he : F ∅ = f := by
    simp only [F,card_empty,pow_zero,one_smul,sum_empty,sub_zero]
    rfl
  have hm : (∅ : Finset ι) ∈ s.powerset := mem_powerset.mpr (empty_subset s)
  rw [←add_sum_erase s.powerset F hm,he] at h0
  rw [eq_neg_of_add_eq_zero_left h0]
  apply B.neg_mem
  refine B.sum_mem ?_
  intro z hz
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  have hsB : strip (H i) (k+1) ≤ B :=
    le_iSup_of_le (H i) (le_iSup_of_le (mem_image_of_mem H (mem_powerset.mp hz hi)) le_rfl)
  apply B.smul_mem
  apply hsB
  apply in_strip.mpr
  intro x hx
  change (f.compLinearMap _).curryLeft x = 0
  rw [AlternatingMap.curryLeft_compLinearMap]
  have hx' := in_strip.mp hf (hP z (mem_powerset.mp hz) i hi x hx)
  rw [LinearMap.mem_ker.mp hx']
  rfl

end NullWindow
end
