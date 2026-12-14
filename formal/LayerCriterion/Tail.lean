import LayerCriterion.CountableSupport

/-! A countable sum on distinct coordinates, with every tail divisible
by a prescribed common factor. This is not a topological argument. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

lemma tails {i : ℕ → I} (inj : Injective i) (w : ℕ → R) :
    ∃ z : Space R I, ∀ n a, (∀ k, n < k → a ∣ w k) →
      ∃ y : Space R I, z = (∑ k ∈ range (n+1), w k • unit R (i k)) + a • y := by
  classical
  let z := Function.extend i w (fun _ => (0 : R))
  have off (j : I) (h : j ∉ Set.range i) : z j = 0 := Function.extend_apply' _ _ _ h
  have hz : z ∈ countable R I := by
    apply (Set.countable_range i).mono
    exact fun j hj => by by_contra n; exact hj (off j n)
  refine ⟨⟨z,hz⟩, ?_⟩
  intro n a h
  simp_rw [add_comm (∑ k ∈ range (n+1), w k • unit R (i k)), ← sub_eq_iff_eq_add]
  apply divisible
  intro j
  simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,unit_at]
  by_cases hj : j ∈ Set.range i
  · obtain ⟨k,rfl⟩ := hj
    simp only [z,inj.extend_apply, inj.eq_iff]
    by_cases hk : k ∈ range (n+1)
    · rw [sum_eq_single_of_mem k hk]
      · simp
      · intro l _ ne; simp [Ne.symm ne]
    · rw [sum_eq_zero]
      · rw [sub_zero]; apply h; simp at hk;omega
      · intro l mem
        have e : k ≠ l := by rintro rfl;exact hk mem
        simp [e]
  · rw [off j hj]
    rw [sum_eq_zero]
    · simp
    · intro k _
      have e : j ≠ i k := fun t => hj ⟨k,t.symm⟩
      simp [e]

end
end LayerCriterion.Chase
