import FlagPacking.Stabilizer
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma

/-! The regular right action on pointed subsets forced by equality. -/
namespace FlagPacking
open NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}
variable [Nonempty I] [Nonempty J] [Nonempty K]

abbrev Flags {Ω : Type*} [DecidableEq Ω] (P : Finset Ω) (c : ℕ) :=
  Σ A : ↥(P.powersetCard c), ↥A.val

lemma flag_card {Ω : Type*} [DecidableEq Ω] (P : Finset Ω) (c : ℕ) :
    card (Flags P c) = c * P.card.choose c := by
  rw [Fintype.card_sigma]
  have h : ∀ A : ↥(P.powersetCard c), card ↥A.val = c := fun A =>
    (Fintype.card_coe _).trans (mem_powersetCard.mp A.property).2
  simp only [h,sum_const,card_univ,Fintype.card_coe,card_powersetCard,Nat.nsmul_eq_mul]
  rw [mul_comm]

def points (x : I → G) := univ.image (cell x)
def block (x : I → G) (z : K → G) (g : G) := univ.image (fun k => cell x (z k*g))

lemma degree_of_atomic (H : UniqueTriple x y z) (ht : Packed G I J K)
    (d : Normalized x) (atoms : Atomic x) :
    (points x).card = width (card J) (card K) := by
  have h : Set.MapsTo (cell x) ↑(univ : Finset G) ↑(points x) :=
    fun _ hg => mem_image_of_mem _ hg
  have u := card_eq_sum_card_fiberwise h
  have s (A : Finset G) (hA : A ∈ points x) :
      (univ.filter fun g => cell x g = A).card = card I := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hA
    rw [← cell_size H r]
    congr 1
    ext g
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun f => f.subset (d.self g),fun hg => atoms (d.self g) hg⟩
  rw [sum_const_nat s,card_univ,ht.size,mul_comm] at u
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos u.symm

lemma degree (H : UniqueTriple x y z) (ht : Sharp G I J K) (d : Normalized x) :
    (points x).card = width (card J) (card K) :=
  degree_of_atomic H ht.toPacked d (fun _ _ _ => partition H ht)

omit [Fintype G] [Fintype J] [Nonempty K] in
lemma block_card (H : UniqueTriple x y z) (g : G) : (block x z g).card = card K := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [block,card_image_of_injective,card_univ]
  intro k k' e
  have u : (x i)⁻¹ * (z k*g) ∈ cell x (z k'*g) := e.subset (in_cell.mpr ⟨i,rfl⟩)
  obtain ⟨i',hi⟩ := in_cell.mp u
  exact congrArg Prod.snd (pairs H g (a₁ := (i,k)) (a₂ := (i',k')) hi.symm)

omit [Fintype G] [Fintype J] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma from_block (w g : G) :
    w ∈ bag x z g ↔ ∃ A ∈ block x z g, w ∈ A := by
  constructor
  · intro hw
    obtain ⟨i,k,hi⟩ := in_bag.mp hw
    exact ⟨_,mem_image_of_mem _ (mem_univ k),in_cell.mpr ⟨i,hi⟩⟩
  rintro ⟨A,hA,hw⟩
  obtain ⟨k,_,rfl⟩ := mem_image.mp hA
  exact cell_in _ _ _ _ hw

def flag (H : UniqueTriple x y z) (d : Normalized z) (g : G) :
    Flags (points x) (card K) :=
  ⟨⟨block x z g,mem_powersetCard.mpr ⟨by
    intro w hw
    obtain ⟨k,_,rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem _ (mem_univ _),block_card H g⟩⟩,
   ⟨cell x g,by
      obtain ⟨k,hk⟩ := d
      exact mem_image.mpr ⟨k,mem_univ _,by rw [hk,one_mul]⟩⟩⟩

lemma recover (H : UniqueTriple x y z) (ht : Sharp G I J K) (d : Normalized x)
    (e : Normalized z) {g h : G} (same : flag H e g = flag H e h) : g = h := by
  have a : cell x g = cell x h := congrArg (fun v => v.2.val) same
  have b : block x z g = block x z h := congrArg (fun v => v.1.val) same
  have u : bag x z g = bag x z h := by
    ext w
    rw [from_block,from_block,b]
  have r : g*h⁻¹ ∈ stab (bag x z 1) := by
    rw [stab_bag,one_mul,← shift,u,shift,mul_inv_cancel]
  obtain ⟨k,hk⟩ := (third_stab H ht e _).mp r
  obtain ⟨i,hi⟩ := in_cell.mp (a.subset (d.self g))
  obtain ⟨i₀,h₀⟩ := d
  obtain ⟨k₀,h₁⟩ := e
  have t := pairs H 1 (a₁ := (i,k₀)) (a₂ := (i₀,k)) (by
    simp only [h₁,h₀,hk,inv_one,one_mul,mul_one]
    rw [← hi,mul_inv_cancel_right])
  have v : k₀ = k := congrArg Prod.snd t
  exact mul_inv_eq_one.mp (hk.symm.trans ((congrArg z v.symm).trans h₁))

theorem regular (H : UniqueTriple x y z) (ht : Sharp G I J K) (d : Normalized x)
    (e : Normalized z) : Function.Bijective (flag H e) := by
  rw [Fintype.bijective_iff_injective_and_card,flag_card,degree H ht d]
  exact ⟨fun _ _ => recover H ht d e,ht.size⟩

end FlagPacking
