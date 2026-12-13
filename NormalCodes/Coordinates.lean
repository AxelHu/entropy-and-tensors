import NormalCodes.Solvable
import Mathlib.Data.Nat.Factorization.Basic

/-! # Congruence-preserving Sylow coordinates -/
namespace NormalCodes
open Subgroup
variable {G : Type*} [Group G] [Finite G]
variable {ι : Type*} [Fintype ι] {p : ι → ℕ}

/-- A single bijection, required to respect all normal partitions in both directions. -/
def Coordinates (A : ∀ i, Sylow (p i) G) : Prop :=
  ∃ e : (∀ i, (A i).toSubgroup) ≃ G, ∀ K : Subgroup G, K.Normal →
    ∀ x y, (e x)⁻¹ * e y ∈ K ↔ ∀ i, (x i : G)⁻¹ * (y i : G) ∈ K

lemma size (A : ∀ i, Sylow (p i) G) (pr : ∀ i, (p i).Prime)
    (pi : Function.Injective p) (cover : (Nat.card G).primeFactors ⊆ Finset.univ.image p) :
    Nat.card (∀ i, (A i).toSubgroup) = Nat.card G := by
  have ha (i : ι) : Nat.card (A i).toSubgroup = p i ^ (Nat.card G).factorization (p i) := by
    haveI : Fact (p i).Prime := ⟨pr i⟩
    exact (A i).card_eq_multiplicity
  rw [Nat.card_pi]
  simp_rw [ha]
  let f := fun q => q ^ (Nat.card G).factorization q
  change (∏ i, f (p i)) = _
  rw [← Finset.prod_image (f := f) pi.injOn]
  have h : ∏ q ∈ (Nat.card G).primeFactors, f q = Nat.card G :=
    Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  refine (Finset.prod_subset cover ?_).symm.trans h
  intro q hq hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
  have hi : ¬ p i ∣ Nat.card G :=
    fun h' => hn (Nat.mem_primeFactors.mpr ⟨pr i,h', Nat.card_pos.ne'⟩)
  simp [f,Nat.factorization_eq_zero_of_not_dvd hi]

/-- In the solvable case, multiply the Sylow subgroups in any order. -/
lemma solvable_coordinates [IsSolvable G] (A : ∀ i, Sylow (p i) G)
    (pr : ∀ i, (p i).Prime) (pi : Function.Injective p)
    (cover : (Nat.card G).primeFactors ⊆ Finset.univ.image p) : Coordinates A := by
  classical
  let l := (Finset.univ : Finset ι).toList
  let a : ι → Subgroup G := fun i => (A i).toSubgroup
  let prod : (∀ i, a i) → G := fun x => (l.map fun i => (x i : G)).prod
  have hl : ∀ i : ι, i ∈ l := by simp [l]
  have hnd : l.Nodup := Finset.nodup_toList _
  have hin : Function.Injective prod := by
    intro x y he
    funext i
    exact Subtype.ext (ordered_unique pr pi l hnd a (fun j => (A j).isPGroup')
      (fun j => ↑(x j)) (fun j => ↑(y j)) (fun j => (x j).2) (fun j => (y j).2) he i (hl i))
  refine ⟨Equiv.ofBijective prod ((Nat.bijective_iff_injective_and_card prod).mpr
    ⟨hin, size A pr pi cover⟩), ?_⟩
  intro K hK x y
  let f := QuotientGroup.mk' K
  change (prod x)⁻¹ * prod y ∈ K ↔ _
  rw [← QuotientGroup.eq]
  change f (prod x) = f (prod y) ↔ _
  unfold prod
  rw [← List.prod_map_hom, ← List.prod_map_hom]
  constructor
  · intro he i
    exact QuotientGroup.eq.mp (ordered_unique pr pi l hnd (fun j => (a j).map f)
      (fun j => (A j).isPGroup'.map f) (fun j => f (x j)) (fun j => f (y j))
      (fun j => ⟨_, (x j).2,rfl⟩) (fun j => ⟨_, (y j).2,rfl⟩) he i (hl i))
  · intro h
    exact congrArg List.prod (List.map_congr_left fun j _ => QuotientGroup.eq.mpr (h j))

end NormalCodes
