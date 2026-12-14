import DigitTPP.Separate

/-! Shift the marked first entry in the quotient by the inverting element. -/
noncomputable section
namespace DigitTPP
variable {G : Type*} [Group G] {A : Subgroup G} {t : G}

theorem prism (inv : Inverts A t) : Nonempty (Prism A t (G ⧸ A)) := by
  choose f hf using (QuotientGroup.mk_surjective (s:=A))
  let k (g : G) := (↑(g⁻¹) : G ⧸ A)
  let a (g : G) : A := ⟨g * f (k g), by
    have h := QuotientGroup.eq.mp (show (↑(g⁻¹) : G ⧸ A) = ↑(f (k g)) from (hf _).symm)
    rwa [inv_inv] at h⟩
  refine ⟨⟨fun u => (f u)⁻¹, fun g => (a (t⁻¹*g))⁻¹, a,
    fun g => k (t⁻¹*g), k, ?_, ?_⟩⟩
  · intro g
    rw [Subgroup.coe_inv,← inv]
    change g = t * (t⁻¹*g*f (k (t⁻¹*g))) * t⁻¹ * t * (f (k (t⁻¹*g)))⁻¹
    group
  · intro g
    exact (mul_inv_cancel_right _ _).symm

end DigitTPP
