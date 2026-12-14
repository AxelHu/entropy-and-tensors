import PowerCover.Marked
import PowerCover.Sets

/-! The square-index bound for arbitrary subsets. -/
noncomputable section
namespace PowerCover
variable {G A : Type*} [Group G] [Group A] {I J K : Type*}

theorem index_bound [Finite A] [Finite G] (π : G →* A) (onto : Function.Surjective π)
    (quiet : Quiet π) {x : I → G} {y : J → G} {z : K → G} (h : UniqueTriple x y z) :
    Nat.card I * Nat.card J * Nat.card K ≤ Nat.card A ^ 2 * Nat.card G := by
  have full := MonoidHom.range_eq_top.mpr onto
  choose s hs using onto
  let r (g : G) : π.ker := ⟨g * (s (π g))⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hs,mul_inv_cancel]⟩
  letI : CommGroup π.ker := { (inferInstance : Group π.ker) with
    mul_comm := fun a b => Subtype.ext (quiet a.val b.val a.property b.property).eq }
  let f (t : I × J × K) : (A × A) × (A × π.ker) :=
    ((π (x t.1), π (y t.2.1)), π (z t.2.2), r (x t.1) * r (y t.2.1) * r (z t.2.2))
  have q (g g' : G) (e : π g = π g') :
      g * g'⁻¹ = (r g * (r g')⁻¹).val := by
    change g * g'⁻¹ = g * (s (π g))⁻¹ * (g' * (s (π g'))⁻¹)⁻¹
    rw [e]
    group
  rw [mul_assoc, ← Nat.card_prod, ← Nat.card_prod, sq, ClassThree.split π,
    full,Subgroup.card_top,
    ← Nat.card_prod, ← Nat.card_prod, ← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  rintro ⟨a,b,c⟩ ⟨d,e,g⟩ eq
  simp only [f,Prod.mk.injEq] at eq
  obtain ⟨⟨hx,hy⟩,hz,hp⟩ := eq
  have eq' : (r (x a) * (r (x d))⁻¹) * (r (y b) * (r (y e))⁻¹) *
      (r (z c) * (r (z g))⁻¹) = 1 := by
    rw [← mul_inv_eq_one.mpr hp]
    simp only [mul_inv_rev]
    ac_rfl
  obtain ⟨rfl,rfl,rfl⟩ := h a d b e c g (by
    rw [q _ _ hx,q _ _ hy,q _ _ hz]
    exact congrArg Subtype.val eq')
  rfl

end PowerCover
