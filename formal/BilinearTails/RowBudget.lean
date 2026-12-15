import BilinearTails.Delete

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearMoments

variable [Fintype ι] [FiniteDimensional K V]
variable (U : ι → Submodule K (Dual K V)) (B : ι → Bi K V)

theorem shadow_total (hb : ∀ x, pack B x ∈ relations U)
    (ha : ∀ i, ZeroDiag (B i)) (hn : 3 ≤ Fintype.card ι) :
    Fintype.card ι * (2 * finrank K (LinearMap.range (shadow U B))) ≤ ∑ i, rk (B i) := by
  rw [← card_univ (α:=ι), ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  have hc : 1 < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (univ.erase i).card)
  obtain ⟨k,hk,hkj⟩ := exists_mem_ne hc j
  exact shadow_rank U B hb ha (mem_erase.mp hj).1 (mem_erase.mp hk).1 hkj

abbrev spaces (B : ι → Bi K V) := fun i => LinearMap.range (B i)

omit [Fintype ι] in
theorem joint_image (ha : ∀ i, ZeroDiag (B i)) :
    finrank K ↥(⨆ i, spaces B i) ≤ finrank K (LinearMap.range (pack B)) := by
  have h : iSup (spaces B) ≤ (LinearMap.ker (pack B)).dualAnnihilator := by
    refine iSup_le fun i => ?_
    rw [show spaces B i = LinearMap.range (B i) from rfl, skew_image (ha i)]
    intro x hx
    rw [Submodule.mem_dualAnnihilator] at hx ⊢
    exact fun y hy => hx y (congrFun (show pack B y = 0 from hy) i)
  exact (Submodule.finrank_mono h).trans_eq (codim_ann (pack B))

/-- Summation loses at most two dimensions of rank per ordinary
linear relation, even in characteristic two. -/
theorem joint_loss (ha : ∀ i, ZeroDiag (B i)) :
    ∑ i, rk (B i) ≤ finrank K (LinearMap.range (summation.comp (pack B))) +
       2 * finrank K (relations (spaces B)) := by
  rw [LinearMap.range_comp]
  have h1 := FactorialThreshold.image_cost summation (LinearMap.range (pack B))
  have h2 := family_count (spaces B)
  have h3 := joint_image B ha
  have h4 : LinearMap.range (pack B) ⊓ LinearMap.ker summation ≤ relations (spaces B) := by
    refine inf_le_inf ?_ le_rfl
    rintro _ ⟨x,rfl⟩ i
    exact ⟨x,rfl⟩
  have h5 := Submodule.finrank_mono h4
  change _ + _ = ∑ i, rk (B i) at h2
  unfold relations at h5 ⊢
  omega

end BilinearTails
end
