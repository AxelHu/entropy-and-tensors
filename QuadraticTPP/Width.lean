import QuadraticTPP.Null
import QuadraticTPP.Twist

/-! The two projections above the phase radical occupy independent space. -/
noncomputable section
namespace QuadraticTPP.Form
open Subgroup ClassThree
open scoped commutatorElement
variable {G : Type*} [Group G] (t : Form G) (χ : t.W →* ℂ)
variable [Fintype t.V] (h : (∑ v, χ (t.q v)) ≠ 0)
include h

lemma reduce (u v : t.V) : χ (t.B u v) = χ (t.c (t.a v) (t.b u)) := by
  have e : t.π (t.a v * t.b v) = t.π (t.c' v)⁻¹ := by
    have q : t.π (t.a v * t.b v * t.c' v) = 1 := v.property
    rw [map_mul] at q
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left q
  rw [B, map_mul, t.toLayer.c_move e, t.central χ h _ (Or.inr (Or.inr
    (mulComm (t.Z.inv_mem v.val.2.2.property) u.val.2.2.property))), one_mul]

lemma together (v w : t.V) (e : t.proj χ (t.a v) = t.proj χ (t.b w)) :
    v ∈ rad (χ ∘ t.q) ∧ w ∈ rad (χ ∘ t.q) := by
  constructor
  · apply period _ h (c := χ (t.q v))
    intro u
    simp only [t.polar, map_mul, t.reduce χ h]
    rw [t.toLayer.move_left χ e, t.central χ h _ (Or.inr (Or.inl
      (mulComm w.val.2.1.property u.val.2.1.property))), one_mul]
  · apply period _ h (c := χ (t.q w))
    intro u
    rw [t.swap χ h u w]
    simp only [t.polar, map_mul, t.reduce χ h]
    rw [t.toLayer.move_right χ e.symm, t.central χ h _ (Or.inl
      (mulComm u.val.1.property v.val.1.property)), one_mul, mul_comm]

lemma width [Finite G] :
    Nat.card t.V ^ 2 ≤ Nat.card (G ⧸ t.twisted χ) * Nat.card (rad (χ ∘ t.q)) ^ 2 := by
  let f : t.V × t.V →* G ⧸ t.twisted χ := MonoidHom.mk'
    (fun v => t.proj χ (t.a v.1) * (t.proj χ (t.b v.2))⁻¹)
    (by intro x y; simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv_rev]; ac_rfl)
  let R := rad (χ ∘ t.q)
  have e : f.ker ≤ R.prod R := by
    rintro ⟨v,w⟩ he
    change t.proj χ (t.a v) * (t.proj χ (t.b w))⁻¹ = 1 at he
    exact t.together χ h v w (mul_inv_eq_one.mp he)
  rw [sq, ← Nat.card_prod, ClassThree.split f]
  apply Nat.mul_le_mul (ClassThree.subcard f.range)
  rw [sq, ← Nat.card_prod]
  exact (ClassThree.mono e).trans_eq (Nat.card_congr (Subgroup.prodEquiv R R).toEquiv)

end QuadraticTPP.Form
