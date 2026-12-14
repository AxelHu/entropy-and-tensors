import NormalCodes.Factor

/-!
# Reflexive subpowers

For a subgroup R of a finite power containing all constant tuples,
the intersection with a power of a fixed Sylow subgroup is itself
a Sylow subgroup. The coordinatewise bijection in the next file
will handle *all* R at once.
-/
namespace NormalCodes
open Subgroup

variable {G I : Type*} [Group G]

def Reflexive (R : Subgroup (I → G)) : Prop := ∀ g : G, (fun _ => g) ∈ R

def portion (R : Subgroup (I → G)) (P : Subgroup G) : Subgroup R where
  carrier := {f | ∀ i, f.val i ∈ P}
  one_mem' _ := P.one_mem
  mul_mem' h k i := P.mul_mem (h i) (k i)
  inv_mem' h i := P.inv_mem (h i)

theorem Reflexive.primary [Finite G] {R : Subgroup (I → G)} (hr : Reflexive R)
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    ∃ Q : Sylow p R, Q.toSubgroup = portion R P.toSubgroup := by
  have hp : IsPGroup p (portion R P.toSubgroup) := by
    intro x
    refine ⟨(Nat.card G).factorization p, ?_⟩
    rw [← P.card_eq_multiplicity]
    apply Subtype.ext
    apply Subtype.ext
    funext i
    let z : P.toSubgroup := ⟨x.val.val i, x.property i⟩
    exact congrArg Subtype.val (show z ^ Nat.card P.toSubgroup = 1 from pow_card_eq_one')
  obtain ⟨Q,hQ⟩ := hp.exists_le_sylow
  refine ⟨Q, le_antisymm ?_ hQ⟩
  intro x hx i
  let ev : R →* G := { toFun := fun x => x.val i, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have he : P.toSubgroup ≤ Q.toSubgroup.map ev := by
    intro g hg
    exact ⟨⟨fun _ => g,hr g⟩,hQ (fun _ => hg),rfl⟩
  change ev x ∈ P.toSubgroup
  rw [← P.is_maximal' (Q.isPGroup'.map ev) he]
  exact mem_map_of_mem ev hx

theorem Reflexive.size [Finite G] [Finite I] {R : Subgroup (I → G)} (hr : Reflexive R)
    (P : ∀ i : Primes G, Sylow i.val G) :
    Nat.card (∀ i, portion R (P i).toSubgroup) = Nat.card R := by
  classical
  have pr (i : Primes G) : i.val.Prime := Nat.prime_of_mem_primeFactors i.property
  choose Q hQ using fun i => @Reflexive.primary G I _ _ R hr i.val ⟨pr i⟩ (P i)
  have he : Nat.card (∀ i, portion R (P i).toSubgroup) = Nat.card (∀ i, (Q i).toSubgroup) := by
    rw [Nat.card_pi, Nat.card_pi]
    exact Finset.prod_congr rfl (fun i _ => by rw [hQ i])
  rw [he]
  refine NormalCodes.size (p := Subtype.val) Q pr Subtype.val_injective ?_
  intro q hq
  have hd : q ∣ Nat.card (I → G) :=
    dvd_trans (Nat.mem_primeFactors.mp hq).2.1 R.card_subgroup_dvd_card
  rw [Nat.card_fun] at hd
  have hp := (Nat.mem_primeFactors.mp hq).1
  have hq' := Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow hd,Nat.card_pos.ne'⟩
  exact Finset.mem_image.mpr ⟨⟨q,hq'⟩,Finset.mem_univ _,rfl⟩

end NormalCodes
