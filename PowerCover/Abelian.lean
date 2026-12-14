import PowerCover.Stable

/-! Adjoining an arbitrary abelian direct factor preserves stability. -/
namespace PowerCover
universe u
variable {H : Type u} [Group H] {A : Type u} [CommGroup A]

noncomputable def pair_step (H A : Type u) [Group H] [CommGroup A] : H × A →* H × A :=
  MonoidHom.mk' (fun x => (1,x.2 ^ Monoid.exponent H))
    (fun x y => Prod.ext (one_mul _).symm (mul_pow x.2 y.2 _))

theorem stable_abelian [Finite H] [Finite A] (h : Stable H) : Stable (H × A) := by
  let n := Monoid.exponent H
  let f := pair_step H A
  have eq (x : H × A) : f x = x^n := Prod.ext (Monoid.pow_exponent_eq_one x.1).symm rfl
  have c (x y : H × A) : Commute (f x) (f y) :=
    Prod.ext rfl (mul_comm (x.2 ^ n) (y.2 ^ n))
  apply stable_step f n eq c
  apply h.of_residual
  let t : f.ker →* A := (MonoidHom.snd _ _).comp f.ker.subtype
  have sep : Residual t.range H := by
    apply abelian_residual
    intro a
    obtain ⟨x,hx⟩ := a.property
    apply Subtype.ext
    change a.val ^ n = 1
    rw [← hx]
    exact congrArg Prod.snd (show f x.val = 1 from x.property)
  intro x hx
  by_cases k : x.val.1 = 1
  · obtain ⟨g,hg⟩ := sep (t.rangeRestrict x) (fun e =>
      hx (Subtype.ext (Prod.ext k (congrArg Subtype.val e))))
    exact ⟨g.comp t.rangeRestrict,hg⟩
  · exact ⟨(MonoidHom.fst _ _).comp f.ker.subtype,k⟩

end PowerCover
