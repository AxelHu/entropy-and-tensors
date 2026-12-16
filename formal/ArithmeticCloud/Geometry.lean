import ArithmeticCloud.Denominators

/-! The orbit observables and the six possible unit multipliers. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Q

/-- The pure quaternion i. -/
def axis : Q := ⟨1,2,0,0⟩

def orbit (p : Q) := p * axis * bar p

/-- Squared length of the difference, scaled by 36. The scalar coordinates vanish. -/
def gap (p q : Q) : ℤ :=
  3*(h₁ (orbit p) - h₁ (orbit q))^2 +
  5*(h₂ (orbit p) - h₂ (orbit q))^2 +
  15*(h₃ (orbit p) - h₃ (orbit q))^2

theorem orbit_scalar (p : Q) : h₀ (orbit p) = 0 := by
  dsimp [h₀, orbit, mul_def, times, bar, axis]; ring

theorem gap_formula (p q : Q) :
    gap p q = 108*(N p-N q)^2 + 12*(5*h₂ (bar p*q)^2 + 15*h₃ (bar p*q)^2) := by
  dsimp [gap, h₁, h₂, h₃, orbit, mul_def, times, bar, axis, N]
  ring

theorem gap_equal (p q : Q) (h : N p = N q) :
    gap p q = 60*h₂ (bar p*q)^2 + 180*h₃ (bar p*q)^2 := by
  rw [gap_formula, h]; ring

def units : Finset Q :=
  {⟨-1,-1,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,-1,0,0⟩, ⟨0,1,0,0⟩, ⟨1,0,0,0⟩, ⟨1,1,0,0⟩}

theorem card_units : units.card = 6 := by decide

theorem mem_units {p : Q} (hp : N p = 1) : p ∈ units := by
  have e := ellipsoid p
  rw [hp] at e
  have d : p.d = 0 := by
    by_contra hd
    have aux : 1 ≤ p.d^2 := by
      rcases lt_or_gt_of_ne hd with h | h
      · nlinarith [show p.d ≤ -1 by omega]
      · nlinarith [show 1 ≤ p.d by omega]
    unfold h₂ at e
    nlinarith [sq_nonneg (h₀ p),sq_nonneg (h₁ p),sq_nonneg (h₃ p)]
  have c : p.c = 0 := by
    by_contra hc
    have aux : 1 ≤ p.c^2 := by
      rcases lt_or_gt_of_ne hc with h | h
      · nlinarith [show p.c ≤ -1 by omega]
      · nlinarith [show 1 ≤ p.c by omega]
    unfold h₃ at e
    rw [d] at e
    nlinarith [sq_nonneg (h₀ p),sq_nonneg (h₁ p),sq_nonneg (h₂ p)]
  unfold N at hp
  rw [d,c] at hp
  have a : -1 ≤ p.a ∧ p.a ≤ 1 := by
    have : p.a^2 ≤ 2 := by nlinarith [sq_nonneg (p.a-p.b),sq_nonneg p.b]
    constructor <;> by_contra! h <;>
      first | nlinarith [show p.a ≤ -2 by omega] | nlinarith [show 2 ≤ p.a by omega]
  have b : -1 ≤ p.b ∧ p.b ≤ 1 := by
    have : p.b^2 ≤ 2 := by nlinarith [sq_nonneg (p.a-p.b),sq_nonneg p.a]
    constructor <;> by_contra! h <;>
      first | nlinarith [show p.b ≤ -2 by omega] | nlinarith [show 2 ≤ p.b by omega]
  simp only [units, Finset.mem_insert, Finset.mem_singleton, Q.ext_iff]
  rcases show p.a = -1 ∨ p.a = 0 ∨ p.a = 1 by omega with u | u | u <;>
    rcases show p.b = -1 ∨ p.b = 0 ∨ p.b = 1 by omega with v | v | v <;>
    simp [u,v,c,d] at hp ⊢

end Q

end ArithmeticCloud
