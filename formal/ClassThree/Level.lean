import ClassThree.Count

/-! # Taking a kernel once the polar map vanishes mod a subgroup -/
namespace ClassThree
open Subgroup
variable {L H : Type*} [Group L] [CommGroup H] [Finite H]

def pol (f : L → H) (x y : L) := f (x*y) / (f x * f y)

theorem level (P : Subgroup L) {U R : Subgroup H} (hr : R ≤ U)
    {f : L → H} (hf : ∀ x ∈ P, f x ∈ U)
    (hp : ∀ x ∈ P, ∀ y ∈ P, pol f x y ∈ R) :
    ∃ Q : Subgroup L, Q ≤ P ∧ (∀ x ∈ Q, f x ∈ R) ∧
      Nat.card P * Nat.card R ≤ Nat.card Q * Nat.card U := by
  let q := QuotientGroup.mk' R
  let F : P →* H ⧸ R := MonoidHom.mk'
    (fun x : P => q (f x)) (fun x y => by
      have he : q (pol f x y) = 1 := (QuotientGroup.eq_one_iff _).mpr
        (hp x x.property y y.property)
      rw [pol,map_div,map_mul,div_eq_one] at he
      exact he)
  refine ⟨F.ker.map P.subtype,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · rintro _ ⟨x,hx,rfl⟩
    exact (QuotientGroup.eq_one_iff _).mp (show q (f x) = 1 from MonoidHom.mem_ker.mp hx)
  · have h : F.range ≤ U.map q := by
      rintro _ ⟨x,rfl⟩; exact ⟨f x,hf x x.property,rfl⟩
    rw [card_map_of_injective P.subtype_injective,split F]
    calc
      _ ≤ Nat.card (U.map q) * Nat.card F.ker * Nat.card R := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (mono h))
      _ = Nat.card F.ker * (Nat.card (U.map q) * Nat.card R) := by ring
      _ = _ := congrArg _ (image_card hr)

end ClassThree
