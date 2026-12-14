import FlagPacking.Rigid
import NeumannGap.Boundary

/-! Tightness turns the edge union into a cover and forces an initial cluster. -/
namespace FlagPacking
open NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

variable [Nonempty I] [Nonempty J] [Nonempty K]
/-- Saturation of Neumann's bound in its first coordinate. -/
def Packed (G I J K : Type*) [Fintype G] [Fintype I] [Fintype J] [Fintype K] : Prop :=
  card G + card I = card I * card J + card I * card K

omit [Group G] [DecidableEq G] [Nonempty I] [Nonempty J] [Nonempty K] in
lemma Packed.flip (h : Packed G I J K) : Packed G I K J := h.trans (Nat.add_comm _ _)

omit [Nonempty I] [Nonempty K] in
lemma cover (H : UniqueTriple x y z) (ht : Packed G I J K)
    {g h : G} {j : J} {k : K} (e : z k * g = y j * h) :
    bag x z g ∪ bag x y h = univ :=
  eq_univ_of_card _ (Nat.add_right_cancel ((footprint H e).trans ht.symm))

omit [Nonempty I] [Nonempty K] in
lemma anchor (H : UniqueTriple x y z) (ht : Packed G I J K) (k l : K) :
    bag x z ((z k)⁻¹ * z l) = bag x z 1 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  let h := (y j)⁻¹ * z l
  have e : z k * ((z k)⁻¹ * z l) = y j * h := by unfold h; group
  have e' : z l * 1 = y j * h := by unfold h; group
  have f := cover H ht e
  have f' := cover H ht e'
  have t := overlap H _ _ _ _ e
  have t' := overlap H _ _ _ _ e'
  rw [e] at t
  rw [e'] at t'
  ext w
  by_cases hw : w ∈ bag x y h
  · have u := Finset.ext_iff.mp (t.trans t'.symm) w
    simpa only [mem_inter,hw,and_true] using u
  have u := Finset.ext_iff.mp (f.trans f'.symm) w
  simpa only [mem_union,hw,or_false] using u

lemma cluster (H : UniqueTriple x y z) (ht : Packed G I J K) :
    card K ≤ count (card I) (p x z) 0 := by
  obtain ⟨l⟩ := ‹Nonempty K›
  obtain ⟨i⟩ := ‹Nonempty I›
  let r (k : K) := (z k)⁻¹ * z l
  have inj : Function.Injective r := by
    intro k k' e
    have f : z k = z k' := inv_injective (mul_right_cancel e)
    exact congrArg Prod.snd (pairs H 1 (a₁ := (i,k)) (a₂ := (i,k')) (by simp [f]))
  rw [← card_univ,← card_image_of_injective _ inj]
  apply card_le_card
  intro g hg
  obtain ⟨k,_,rfl⟩ := mem_image.mp hg
  simp [p,r,anchor H ht]

lemma system (H : UniqueTriple x y z) (ht : Packed G I J K) :
    System (card I) (card J) (card K) (p x z) (q x y z) := by
  refine ⟨Fintype.card_pos,Fintype.card_pos,Fintype.card_pos,cluster H ht,?_,?_⟩
  · intro i hi
    refine transfer (F := fun g => (bag x z g ∩ bag x z 1).card) hi ?_ ?_
    · intro g
      rw [add_comm]
      exact (card_sdiff_add_card_inter _ _).trans (size_bag H _)
    have step : ∀ ⦃g⦄, g ∈ zone (card I) (p x z) i → ∀ (j : J) (k : K),
        (y j)⁻¹ * (z k * g) ∈ zone (card I) (q x y z) (i+1) := by
      intro g hg j k
      rw [mem, Nat.mul_succ]
      exact (outward H (g := g) (j := j) (k := k) (by group)).trans
        (Nat.add_le_add_right (mem.mp hg) _)
    have t := flow H _ _ (fun w => if w ∈ bag x z 1 then 1 else 0) step
    simp only [← card_filter,filter_mem_eq_inter] at t
    exact t
  · intro i hi
    refine transfer (F := fun h => (bag x y h \ bag x z 1).card) hi ?_ ?_
    · intro h
      exact (card_sdiff_add_card_inter _ _).trans (size_bag (flip H) _)
    have step : ∀ ⦃h⦄, h ∈ zone (card I) (q x y z) i → ∀ (k : K) (j : J),
        (z k)⁻¹ * (y j * h) ∈ zone (card I) (p x z) i := by
      intro h hh k j
      have u := inward_exact H (h := h) (g := (z k)⁻¹ * (y j * h)) (j := j) (k := k)
        (by group)
      rw [mem] at hh ⊢
      unfold Packed at ht
      omega
    have t := flow (flip H) _ _ (fun w => if w ∉ bag x z 1 then 1 else 0) step
    simp only [← card_filter,filter_notMem_eq_sdiff] at t
    exact t

theorem bound (H : UniqueTriple x y z) (ht : Packed G I J K) :
    card K * ((card J-1)+card K).choose (card K) ≤ card G := (system H ht).volume

end FlagPacking
