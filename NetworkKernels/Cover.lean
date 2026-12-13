import NetworkKernels.Primary
import NormalCodes.Coordinates

/-! # Elementary covers for arbitrary finite groups -/
namespace NetworkKernels
open Subgroup

abbrev Factors (G : Type*) := ↥(Nat.card G).primeFactors

variable {G : Type*} [Group G] [Finite G]

private lemma prod_sylows {H : Type*} [Group H] [Finite H]
    (hd : Nat.card H ∣ Nat.card G) (P : ∀ i : Factors G, Sylow i.val H) :
    (∏ i, Nat.card (P i).toSubgroup) = Nat.card H := by
  rw [← Nat.card_pi]
  refine NormalCodes.size (p := Subtype.val) P
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective ?_
  intro q hq
  have hg := Nat.primeFactors_mono hd Nat.card_pos.ne' hq
  exact Finset.mem_image.mpr ⟨⟨q,hg⟩,Finset.mem_univ _,rfl⟩

lemma prod_intersections (P : ∀ i : Factors G, Sylow i.val G)
    (N : Subgroup G) [N.Normal] :
    (∏ i, Nat.card (N.subgroupOf (P i).toSubgroup)) = Nat.card N := by
  haveI (i : Factors G) : Fact i.val.Prime :=
    ⟨Nat.prime_of_mem_primeFactors i.property⟩
  let Q := fun i => Sylow.mapSurjective (QuotientGroup.mk'_surjective N) (P i)
  have h (i : Factors G) : Nat.card (P i).toSubgroup =
      Nat.card (Q i).toSubgroup * Nat.card (N.subgroupOf (P i).toSubgroup) := by
    let f := (QuotientGroup.mk' N).comp (P i).toSubgroup.subtype
    have hr : f.range = (Q i).toSubgroup := by
      dsimp [f,Q]
      rw [MonoidHom.range_comp, range_subtype]
    have hk : f.ker = N.subgroupOf (P i).toSubgroup := by
      ext x
      exact QuotientGroup.eq_one_iff x.val
    rw [card_ker_range f, hr, hk]
  apply Nat.mul_left_cancel (show 0 < Nat.card (G ⧸ N) from Nat.card_pos)
  calc
    _ = ∏ i, Nat.card (P i).toSubgroup := by
      simp_rw [h]
      rw [Finset.prod_mul_distrib,prod_sylows (card_quotient_dvd_card N) Q]
    _ = Nat.card G := prod_sylows dvd_rfl P
    _ = _ := card_eq_card_quotient_mul_card_subgroup N

/-- The same elementary subgroups work for all normal subgroups of G.
The order of each normal subgroup divides the product of its intersections
with the elementary layers. For the whole group there is equality. -/
theorem elementary_cover (G : Type*) [Group G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Subgroup G),
      (∀ i, ∃ p : ℕ, p.Prime ∧ Elementary p (A i)) ∧ Cover A := by
  classical
  let P : ∀ i : Factors G, Sylow i.val G := fun i => Classical.choice Sylow.nonempty
  have pr (i : Factors G) := Nat.prime_of_mem_primeFactors i.property
  haveI (i : Factors G) : Fact i.val.Prime := ⟨pr i⟩
  choose J fj B he hb using fun i => primary (P i).isPGroup'
  let A : (Σ i, J i) → Subgroup G :=
    fun z => lift (P z.1).toSubgroup (B z.1 z.2)
  refine ⟨_, inferInstance, A, fun ⟨i,j⟩ => ⟨i.val, pr i, (he i j).lift _ _⟩, ?_, ?_⟩
  · rw [Fintype.prod_sigma]
    refine Eq.trans (Finset.prod_congr rfl ?_) (prod_sylows dvd_rfl P)
    intro i _
    exact (Finset.prod_congr rfl (fun j _ => card_lift _ (B i j))).trans (hb i).size
  intro N hN
  rw [Fintype.prod_sigma, ← prod_intersections P N]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
  exact dvd_trans ((hb i).large _ (hN.subgroupOf _)) (dvd_of_eq (prod_restrict N _ (B i)).symm)

end NetworkKernels
