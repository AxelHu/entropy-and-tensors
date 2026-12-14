import FlagPacking.Flags

/-! The number of distinct translates has an independent sharp lower bound. -/
namespace FlagPacking
open NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}
variable [Nonempty I] [Nonempty J] [Nonempty K]

def orbit (x : I → G) (z : K → G) := univ.image (bag x z)

omit [Nonempty I] [Nonempty K] [Fintype J] in
lemma orbit_size (H : UniqueTriple x y z) :
    card G = count (card I) (p x z) 0 * (orbit x z).card := by
  have q : Set.MapsTo (bag x z) ↑(univ : Finset G) ↑(orbit x z) :=
    fun _ h => mem_image_of_mem _ h
  have e := card_eq_sum_card_fiberwise q
  have k (A : Finset G) (ha : A ∈ orbit x z) :
      (univ.filter fun g => bag x z g = A).card = count (card I) (p x z) 0 := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    let f (h : G) := h*t
    have u : Function.Injective f := fun _ _ e => mul_right_cancel e
    rw [count,← card_image_of_injective (zone (card I) (p x z) 0) u]
    congr 1
    ext g
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,h⟩
      refine ⟨g*t⁻¹,?_,inv_mul_cancel_right _ _⟩
      rw [in_zero H,stab_bag,one_mul,← shift,h,shift,mul_inv_cancel]
    rintro ⟨r,hr,rfl⟩
    rw [in_zero H,stab_bag,one_mul] at hr
    refine ⟨mem_univ _,?_⟩
    unfold f
    rw [← shift,hr,shift,one_mul]
  rw [sum_const_nat k,card_univ,mul_comm] at e
  exact e

lemma distinct (H : UniqueTriple x y z) (ht : Packed G I J K) :
    (width (card J) (card K)).choose (card K) ≤ (orbit x z).card := by
  have q := orbit_bound H ht
  rw [orbit_size H] at q
  exact Nat.le_of_mul_le_mul_left q (Fintype.card_pos.trans_le (cluster H ht))

omit [Fintype J] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma collapse : (orbit x z).card ≤ (univ.image (block x z)).card := by
  let f (s : Finset (Finset G)) := s.biUnion id
  have h : orbit x z ⊆ (univ.image (block x z)).image f := by
    intro B hB
    obtain ⟨g,_,rfl⟩ := mem_image.mp hB
    refine mem_image.mpr ⟨block x z g,mem_image_of_mem _ (mem_univ _),?_⟩
    ext w
    exact mem_biUnion.trans (from_block w g).symm
  exact (card_le_card h).trans card_image_le

lemma complete (H : UniqueTriple x y z) (ht : Packed G I J K) (d : Normalized x)
    (A : Atomic x) :
    univ.image (block x z) = (points x).powersetCard (card K) := by
  apply eq_of_subset_of_card_le
  · intro C hC
    obtain ⟨g,_,rfl⟩ := mem_image.mp hC
    refine mem_powersetCard.mpr ⟨?_,block_card H g⟩
    intro D hD
    obtain ⟨k,_,rfl⟩ := mem_image.mp hD
    exact mem_image_of_mem _ (mem_univ _)
  rw [card_powersetCard,degree_of_atomic H ht d A]
  exact (distinct H ht).trans collapse

omit [Fintype G] [Fintype J] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma same_block (d : Normalized x) (A : Atomic x) (g h : G) (e : bag x z g = bag x z h) :
    block x z g = block x z h := by
  have imp (u v : G) (f : bag x z u = bag x z v) : block x z u ⊆ block x z v := by
    intro D hD
    obtain ⟨k,_,rfl⟩ := mem_image.mp hD
    have m := f.subset (cell_in x z u k (d.self _))
    obtain ⟨i,l,hi⟩ := in_bag.mp m
    exact mem_image.mpr ⟨l,mem_univ _,A (in_cell.mpr ⟨i,hi⟩) (d.self _)⟩
  exact Subset.antisymm (imp g h e) (imp h g e.symm)

lemma transitive (H : UniqueTriple x y z) (ht : Packed G I J K) (d : Normalized x)
    (A : Atomic x) (e : Normalized z) : Function.Surjective (flag H e) := by
  rintro ⟨⟨D,hD⟩,⟨t,ht'⟩⟩
  obtain ⟨g,_,h⟩ := mem_image.mp ((complete H ht d A).symm.subset hD)
  have f : t ∈ block x z g := h.symm.subset ht'
  obtain ⟨k,_,hk⟩ := mem_image.mp f
  have m : bag x z (z k) = bag x z 1 := by
    obtain ⟨l,hl⟩ := e
    simpa [hl] using anchor H ht l k
  have b : block x z (z k*g) = D := by
    apply Eq.trans _ h
    apply same_block d A
    rw [← shift,m,shift,one_mul]
  refine ⟨z k*g,?_⟩
  clear h
  subst D t
  rfl

lemma atomic_small (H : UniqueTriple x y z) (ht : Packed G I J K) (d : Normalized x)
    (A : Atomic x) :
    (orbit x z).card ≤ (width (card J) (card K)).choose (card K) := by
  have e := collapse (x := x) (z := z)
  rwa [complete H ht d A,card_powersetCard,degree_of_atomic H ht d A] at e

theorem minimal_iff (H : UniqueTriple x y z) (ht : Packed G I J K) (d : Normalized x)
    (b : 2 ≤ card J) :
    (orbit x z).card = (width (card J) (card K)).choose (card K) ↔
    ∃ L : Subgroup G, ∀ g, g ∈ L ↔ ∃ i, x i = g := by
  constructor
  · intro e
    have m : MinimalOrbit J x z := ⟨ht, by rw [orbit_size H,e];rfl⟩
    haveI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp b
    obtain ⟨j,j',ne⟩ := exists_pair_ne J
    have a : Atomic x := fun _ _ _ => partition_of_orbit H m j j' ne
    exact ⟨_,a.stabilizer d⟩
  rintro ⟨L,e⟩
  exact Nat.le_antisymm (atomic_small H ht d (atomic_of_subgroup L e)) (distinct H ht)

end FlagPacking
