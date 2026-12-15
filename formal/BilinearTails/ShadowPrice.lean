import BilinearTails.Rectangle
import BilinearTails.Bottleneck

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearMoments

variable [Fintype ι] [FiniteDimensional K V]
variable (U : ι → Submodule K (Dual K V))
    (A : Submodule K (ι → Bi K V))

omit [FiniteDimensional K V] in
def reduce : (ι → Bi K V) →ₗ[K] (V →ₗ[K] ((ι → Dual K V) ⧸ smaller U)) where
  toFun B := shadow U B
  map_add' _ _ := by ext; simp [shadow,pack]; rfl
  map_smul' _ _ := by ext; simp [shadow,pack]; rfl

omit [FiniteDimensional K V] in
abbrev supportAt (i : ι) := (smaller U).map (LinearMap.proj i)

omit [FiniteDimensional K V] in
lemma joint_le {i j k : ι} (hij : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    (⨅ a, U a) ≤ supportAt U i := by
  intro y hy
  refine ⟨_,pair_erased U hki hkj ((iInf_le U i) hy) ((iInf_le U j) hy),?_⟩
  simp [LinearMap.proj_apply,Pi.single_eq_of_ne hij.symm]

theorem joint_size (hn : 3 ≤ Fintype.card ι) :
    finrank K ↥(⨅ i, U i) ≤ finrank K (smaller U) := by
  obtain ⟨i,_⟩ := card_pos.mp (by rw [card_univ];omega : 0 < #(univ : Finset ι))
  have hc : 1 < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ];omega
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (univ.erase i).card)
  obtain ⟨k,hk,hkj⟩ := exists_mem_ne hc j
  have he := joint_le U (mem_erase.mp hj).1 (mem_erase.mp hk).1 hkj
  exact (Submodule.finrank_mono he).trans (Submodule.finrank_map_le _ _)

/-- The leading term of the near-free estimate. -/
theorem shadow_price (hb : ∀ B ∈ A, ∀ x, pack B x ∈ relations U)
    (ha : ∀ B ∈ A, ∀ i, ZeroDiag (B i)) (hn : 3 ≤ Fintype.card ι)
    (hr : ∀ B ∈ A, ∑ i, rk (B i) ≤ r) :
    2 * Fintype.card ι * finrank K (A.map (reduce U)) ≤
       r * finrank K (relations U) := by
  let Z := (relations U).map (smaller U).mkQ
  have hout : ∀ C ∈ A.map (reduce U), ∀ x, C x ∈ Z := by
    rintro _ ⟨B,hB,rfl⟩ x
    exact ⟨pack B x, hb B hB x,rfl⟩
  have hin : ∀ C ∈ A.map (reduce U), (LinearMap.ker C).dualAnnihilator ≤ ⨅ i, U i := by
    rintro _ ⟨B,hB,rfl⟩
    refine le_iInf fun i => (row_le (ha B hB i) (ker_le U B (hb B hB) i)).trans ?_
    rintro _ ⟨x,rfl⟩
    exact (hb B hB x).1 i
  obtain ⟨C,⟨B,hB,rfl⟩,hc⟩ := rectangle _ _ _ hout hin
  have hh := FactorialThreshold.image_cost (smaller U).mkQ (relations U)
  have he : smaller U ≤ relations U := iSup_le (fun i => inf_le_left)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr he] at hh
  have hcost : finrank K Z + finrank K ↥(⨅ i, U i) ≤ finrank K (relations U) :=
    (Nat.add_le_add_left (joint_size U hn) _).trans_eq hh
  have hrank := (shadow_total U B (hb B hB) (ha B hB) hn).trans (hr B hB)
  rw [← mul_assoc,mul_comm (Fintype.card ι)] at hrank
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul hrank hcost

end BilinearTails
end
