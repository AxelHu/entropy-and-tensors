import PowerCover.Solvable

/-! In derived length two the pullback itself suffices, with central kernel. -/
namespace PowerCover
open Subgroup
universe u
variable {H : Type u} [Group H] [Finite H]

omit [Finite H] in
theorem left_central {A D : Type u} [Group A] [CommGroup D]
    (f : H →* A) (g : D →* A) : (left f g).ker ≤ center (fiber f g) := by
  intro x hx
  have e : x.val.1 = 1 := hx
  apply mem_center_iff.mpr
  intro y
  exact Subtype.ext (Prod.ext (by
      change y.val.1 * x.val.1 = x.val.1 * y.val.1
      simp [e]) (mul_comm y.val.2 x.val.2))

omit [Finite H] in
theorem left_disjoint {A D : Type u} [Group A] [CommGroup D]
    (f : H →* A) (g : D →* A) :
    (left f g).ker ⊓ commutator (fiber f g) = ⊥ := by
  let snd := (MonoidHom.snd H D).comp (fiber f g).subtype
  apply le_bot_iff.mp
  intro x hx
  have h₁ : x.val.1 = 1 := hx.1
  have h₂ : x.val.2 = 1 := Abelianization.commutator_subset_ker snd hx.2
  exact Subgroup.mem_bot.mpr (Subtype.ext (Prod.ext h₁ h₂))

theorem metabelian (h : derivedSeries H 2 = ⊥) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (π : G →* H),
      Function.Surjective π ∧ π.ker ≤ center G ∧ π.ker ⊓ commutator G = ⊥ ∧ Laws [Nat.card H] G ∧
      ∀ (ι : Type) [Finite ι] (U : Subgroup (ι → G)), Trivial U := by
  classical
  letI : Finite (Abelianization H) := (inferInstance : Finite (H ⧸ commutator H))
  letI := Fintype.ofFinite (Abelianization H)
  let f : H →* Abelianization H := Abelianization.of
  obtain ⟨D,_,_,g,hg,ok⟩ := thicken f (first (descend h))
  exact ⟨fiber f g, inferInstance, inferInstance, left f g, left_surjective f g hg,
    left_central f g, left_disjoint f g, ok, fun ι _ U => hereditary ok ι U⟩

end PowerCover
