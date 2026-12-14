import LayerCriterion.Tail
import LayerCriterion.Selection

/-! Chase's diagonal argument in the countable-support module. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

lemma bounded {t : ℕ → R} (ht : Shrinking t)
    (f : Space R I →ₗ[R] (J →₀ R)) : Bounded t (fun i => f (unit R i)) := by
  by_contra n
  obtain ⟨v,i,j,hi,hj,hv,off,bad⟩ := extract ht n
  obtain ⟨z,hz⟩ := tails hi v
  apply Set.infinite_range_of_injective hj
  apply (f z).support.finite_toSet.subset
  rintro _ ⟨k,rfl⟩
  simp only [Finset.mem_coe,Finsupp.mem_support_iff]
  intro e
  obtain ⟨w,hw⟩ := hz k (v (k+1)) (fun l h => hv _ _ h)
  have b := congrArg (fun u => f u (j k)) hw
  simp only [e, map_add,map_smul,map_sum,Finsupp.add_apply,Finsupp.finset_sum_apply,
    Finsupp.smul_apply,smul_eq_mul] at b
  rw [sum_range_succ, sum_eq_zero (s := range k),zero_add] at b
  · exact bad k ⟨-f w (j k),by rw [mul_neg];exact eq_neg_of_add_eq_zero_left b.symm⟩
  · intro l hl
    rw [off l k (mem_range.mp hl),mul_zero]

end
end LayerCriterion.Chase
