import PowerCover.Abelian
import PowerCover.Central

/-! Exact criterion for the existence of a stable group mapping onto H
with kernel disjoint from the derived group. -/
namespace PowerCover
open Subgroup
universe u
variable {H A : Type u} [Group H] [Finite H] [CommGroup A] [Fintype A]

theorem stable_thicken (f : H →* A) (h : Stable f.ker) :
    ∃ (D : Type u) (_ : CommGroup D) (_ : Finite D) (g : D →* A),
      Function.Surjective g ∧ Stable (fiber f g) := by
  let n := Nat.card H
  haveI : NeZero n := ⟨Nat.card_pos.ne'⟩
  haveI : NeZero (n * Nat.card A) := ⟨Nat.mul_ne_zero (NeZero.ne _) Nat.card_pos.ne'⟩
  let D := Box A n
  haveI : Finite (Multiplicative (ZMod (n * Nat.card A))) :=
    (inferInstance : Finite (ZMod (n * Nat.card A)))
  let g := thick A n
  refine ⟨D,inferInstance,inferInstance,g,thick_onto A n,?_⟩
  let G := fiber f g
  have pow (x : G) : (x ^ n).val = (1,x.val.2 ^ n) :=
    Prod.ext pow_card_eq_one' rfl
  let u : G →* G := MonoidHom.mk' (fun x => x^n) (by
    intro x y
    apply Subtype.ext
    rw [Subgroup.coe_mul,pow,pow,pow]
    exact Prod.ext (one_mul _).symm (mul_pow x.val.2 y.val.2 _))
  have hc (x y : G) : Commute (u x) (u y) := by
    apply Subtype.ext
    change (x^n).val * (y^n).val = (y^n).val * (x^n).val
    rw [pow,pow]
    exact Prod.ext rfl (mul_comm _ _)
  apply stable_step u n (fun _ => rfl) hc
  apply (stable_abelian (A:=D) h).of_residual
  have mem (x : u.ker) : x.val.val.1 ∈ f.ker := by
    have e : x.val ^ n = 1 := x.property
    have hd : x.val.val.2 ^ n = 1 := congrArg (fun a : G => a.val.2) e
    exact (show f x.val.val.1 = g x.val.val.2 from x.val.property).trans
      (thick_kills A n _ hd)
  let i : u.ker →* f.ker × D :=
    MonoidHom.mk' (fun x => (⟨x.val.val.1,mem x⟩,x.val.val.2)) (fun _ _ => rfl)
  exact residual_of_inj i (fun _ _ e =>
    Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun a : f.ker × D => a.1.val) e)
      (congrArg (fun a : f.ker × D => a.2) e))))

theorem sufficient (h : Stable (commutator H)) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (π : G →* H),
      Function.Surjective π ∧ π.ker ≤ center G ∧ π.ker ⊓ commutator G = ⊥ ∧ Stable G := by
  classical
  letI : Finite (Abelianization H) := (inferInstance : Finite (H ⧸ commutator H))
  letI := Fintype.ofFinite (Abelianization H)
  let f : H →* Abelianization H := Abelianization.of
  have hf : Stable f.ker := by rw [show f.ker = commutator H from Abelianization.ker_of H]; exact h
  obtain ⟨D,_,_,g,hg,s⟩ := stable_thicken f hf
  exact ⟨fiber f g,inferInstance,inferInstance,left f g,left_surjective f g hg,
     left_central f g,left_disjoint f g,s⟩

omit [Finite H] in
theorem necessary {G : Type u} [Group G] (π : G →* H)
    (onto : Function.Surjective π) (disj : π.ker ⊓ commutator G = ⊥) (s : Stable G) :
    Stable (commutator H) := by
  let f := π.comp (commutator G).subtype
  have hf : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro x hx
    have a : x.val ∈ π.ker ⊓ commutator G := ⟨hx,x.property⟩
    rw [disj,mem_bot] at a
    exact mem_bot.mpr (Subtype.ext a)
  have r : f.range = commutator H := by
    unfold f
    rw [MonoidHom.range_comp,range_subtype,
      ← derivedSeries_one, map_derivedSeries_eq onto,derivedSeries_one]
  rw [← r]
  let e := (MonoidHom.ofInjective hf).symm
  exact s.of_residual ((residual_of_inj e.toMonoidHom e.injective).trans
    (residual_of_inj (commutator G).subtype (commutator G).subtype_injective))

theorem stable_cover_iff :
    (∃ (G : Type u) (_ : Group G) (_ : Finite G) (π : G →* H),
      Function.Surjective π ∧ π.ker ≤ center G ∧ π.ker ⊓ commutator G = ⊥ ∧ Stable G) ↔
      Stable (commutator H) := by
  constructor
  · rintro ⟨G,_,_,π,onto,_,disj,s⟩
    exact necessary π onto disj s
  · exact sufficient

end PowerCover
