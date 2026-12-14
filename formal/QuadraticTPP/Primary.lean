import QuadraticTPP.Select
import QuadraticTPP.Width
import QuadraticTPP.Price

/-! Sharp obstruction on a p-group. -/
namespace QuadraticTPP
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

lemma Form.primary (t : Form G) (hp : IsPGroup p G) (h : TPP t.X t.Y t.Z) :
    ∃ χ : t.W →* ℂ, (Nat.card t.X * Nat.card t.Y * Nat.card t.Z ≤ Nat.card G * Nat.card t.W) ∧
    (Nat.card t.X * Nat.card t.Y * Nat.card t.Z)^4 ≤ Nat.card G ^ 4 * Nat.card (G ⧸ t.twisted χ) ∧
    (Nat.card t.X * Nat.card t.Y * Nat.card t.Z)^5 ≤ Nat.card G ^ 6 := by
  classical
  letI := Fintype.ofFinite t.V
  have hv : IsPGroup p (t.X × t.Y × t.Z) := by
    obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp (hp.to_subgroup t.X)
    obtain ⟨b,hb⟩ := IsPGroup.iff_card.mp (hp.to_subgroup t.Y)
    obtain ⟨c,hc⟩ := IsPGroup.iff_card.mp (hp.to_subgroup t.Z)
    exact IsPGroup.of_card (n := a+(b+c)) (by rw [Nat.card_prod, Nat.card_prod,
      ha,hb,hc, pow_add,pow_add])
  obtain ⟨χ, n, d⟩ := select (hv.to_subgroup t.V) (hp.to_subgroup t.W) t.q
    (t.aniso h) t.phase
  refine ⟨χ, ?_⟩
  apply price Nat.card_pos d (Subgroup.index_antitone (t.toLayer.below χ)) (t.width χ n) _
    (card_eq_card_quotient_mul_card_subgroup t.W)
  rw [mul_assoc, ← Nat.card_prod, ← Nat.card_prod, ClassThree.split t.base]
  exact Nat.mul_le_mul_right _ (ClassThree.subcard t.base.range)

end QuadraticTPP
