import ClassThree.Count
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # One scalar character, two radicals -/
namespace ClassThree
open Subgroup
noncomputable section
variable {L W : Type*} [CommGroup L] [CommGroup W] [Finite L] [Finite W]

abbrev Scalar := (AlgebraicClosure ℚ)ˣ

theorem radicals (K : Subgroup L) (U : Subgroup (L →* W))
    {u : L →* W} (hu : u ∈ U) {x : L} (hx : x ∈ K) (hn : u x ≠ 1) :
    ∃ (χ : W →* Scalar) (P : Subgroup L) (R : Subgroup (L →* W)),
      P ≤ K ∧ R < U ∧
      (∀ z ∈ P, ∀ a ∈ U, χ (a z) = 1) ∧
      (∀ a ∈ U, (∀ z ∈ K, χ (a z) = 1) → a ∈ R) ∧
      Nat.card K * Nat.card R ≤ Nat.card P * Nat.card U := by
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    W (AlgebraicClosure ℚ) hn
  let r : U →* K →* Scalar :=
    { toFun := fun a => χ.comp (a.val.comp K.subtype)
      map_one' := by ext x; simp
      map_mul' := by intros; ext x; simp }
  let s : K →* r.range →* Scalar :=
    { toFun := fun z => (MonoidHom.eval z).comp r.range.subtype
      map_one' := by ext a; simp
      map_mul' := by intros; ext a; simp }
  refine ⟨χ,s.ker.map K.subtype,r.ker.map U.subtype,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩; exact a.property
  · constructor
    · rintro _ ⟨a,_,rfl⟩; exact a.property
    · intro h
      obtain ⟨a,ha,he⟩ := h hu
      have d := DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) (⟨x,hx⟩ : K)
      exact hχ (he ▸ (show χ (U.subtype a x) = 1 from d))
  · rintro _ ⟨z,hz,rfl⟩ a ha
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hz)
      (⟨r ⟨a,ha⟩,⟨⟨a,ha⟩,rfl⟩⟩ : r.range)
  · intro a ha H
    refine ⟨⟨a,ha⟩,MonoidHom.mem_ker.mpr ?_,rfl⟩
    apply MonoidHom.ext
    exact fun z => H z z.property
  · have h : Nat.card s.range ≤ Nat.card r.range := by
      haveI : Finite r.range := Finite.of_surjective _ r.rangeRestrict_surjective
      let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
        r.range (AlgebraicClosure ℚ)).some
      exact Nat.card_le_card_of_injective (fun a : s.range => e a.val)
        (e.injective.comp Subtype.val_injective)
    rw [card_map_of_injective U.subtype_injective,card_map_of_injective K.subtype_injective,
       split s,split r]
    calc
      _ ≤ Nat.card r.range * Nat.card s.ker * Nat.card r.ker := by gcongr
      _ = _ := by ring

end
end ClassThree
