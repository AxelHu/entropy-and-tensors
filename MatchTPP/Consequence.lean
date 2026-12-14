import MatchTPP.Preserve
import MatchTPP.Sharp

/-! A single finite lower bound retaining the conjugation action and all cyclic factors. -/
noncomputable section
namespace MatchTPP
open DigitTPP
variable {G J : Type*} [Group G] [Fintype J]

theorem witness {e : ℕ} [NeZero e]
    (ann : ∀ w : Additive (fixed G).W, e • w = 0)
    (g : J → Additive (fixed G).W) (m : J → ℕ)
    (box : ∀ r : J → ℕ, (∀ j, r j ≤ m j) → ∑ t, r t • g t = 0 → ∀ j,r j = 0)
    (k : ℕ) :
    let s := host G (pairing (Fin k) ann)
    let d := ∑ j, m j
    ∃ (x : (Fin k → ZMod e) → s.E) (y : (Fin k → Additive (fixed G).W) → s.E)
      (z : sets (Fin k) d → s.E),
      UniqueTriple x y z ∧ Fintype.card (sets (Fin k) d) = k.choose d ∧
      Nat.card s.E = Nat.card (Fin k → ZMod e) * Nat.card (Fin k → Additive (fixed G).W) *
        Nat.card G ∧ commutator s.E = (commutator G).map s.inc ∧
      ∀ a u, u * s.inc a * u⁻¹ = s.inc (u.t*a*u.t⁻¹) := by
  have e' : Fintype.card ((j : J) × Fin (m j)) = ∑ j, m j := by simp [Fintype.card_sigma]
  dsimp only
  rw [← e']
  obtain ⟨x,y,z,hx,hs,hc,ha⟩ := realize ann (sharp (κ:=Fin k) _ (repeat_free g m box))
  exact ⟨x,y,z,hx,by rw [set_size,Fintype.card_fin],hs,hc,ha⟩

end MatchTPP
