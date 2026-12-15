import NilpotentSystems.Distance

/-! Above half density any four translates contain a triple overlap at some point. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {X A : Type} [AddCommGroup X] [AddCommGroup A] [Fintype X] {P : X → A}

def hit (P : X → A) (x : X) : ℝ := if P x = 0 then 1 else 0

lemma hit_mean (P : X → A) (h : X) :
    (𝔼 x, hit P (x+h)) = mass P :=
  Fintype.expect_equiv (Equiv.addRight h) _ _ fun _ => rfl

lemma crowded (hm : 1/2 < mass P) (h k l : X) :
    ∃ x, 2 < hit P x + hit P (x+h) + hit P (x+k) + hit P (x+l) := by
  by_contra! hn
  have hu := Finset.expect_le_expect (s:=Finset.univ) (fun x _ => hn x)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Finset.expect_add_distrib,
    hit_mean,hit_mean,hit_mean,Fintype.expect_const] at hu
  change mass P + mass P + mass P + mass P ≤ 2 at hu
  linarith

lemma adjacent (hm : 1/2 < mass P) (h : X) : ∃ x, P x = 0 ∧ P (x+h) = 0 := by
  obtain ⟨x,hx⟩ := crowded hm h 0 h
  refine ⟨x,?_⟩
  by_cases h₀ : P x = 0 <;> by_cases h₁ : P (x+h) = 0 <;>
    simp [hit,h₀,h₁] at hx ⊢ <;> norm_num at hx

omit [Fintype X] in
lemma crowded_four {x h : X}
    (hc : 2 < hit P x + hit P (x+h) + hit P (x+h+h) + hit P (x+h+h+h)) :
    (P x = 0 ∧ P (x+h) = 0 ∧ P (x+h+h) = 0) ∨
    (P x = 0 ∧ P (x+h) = 0 ∧ P (x+h+h+h) = 0) ∨
    (P x = 0 ∧ P (x+h+h) = 0 ∧ P (x+h+h+h) = 0) ∨
    (P (x+h) = 0 ∧ P (x+h+h) = 0 ∧ P (x+h+h+h) = 0) := by
  by_cases h₀ : P x = 0 <;> by_cases h₁ : P (x+h) = 0 <;>
    by_cases h₂ : P (x+h+h) = 0 <;> by_cases h₃ : P (x+h+h+h) = 0 <;>
    simp [hit,h₀,h₁,h₂,h₃] at hc ⊢ <;> norm_num at hc

end NilpotentSystems
