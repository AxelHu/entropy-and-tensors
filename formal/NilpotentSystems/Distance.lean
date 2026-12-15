import NilpotentSystems.Integration

/-! The global minimum positive proportion of points moved is exactly one half per remaining layer. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {X A : Type} [AddCommGroup X] [AddCommGroup A] [Fintype X]
  {P : X → A} {c n : ℕ}

lemma support_budget (P : X → A) (h : X) :
    1 - mass (diff P h) ≤ 2 * (1 - mass P) := by
  let Z (x : X) : ℝ := if P x = 0 then 1 else 0
  have h₁ (x : X) : Z (x+h) + Z x ≤ (if diff P h x = 0 then 1 else 0) + (1:ℝ) := by
    by_cases u : P (x+h) = 0 <;> by_cases v : P x = 0 <;>
      simp [Z,diff,u,v]
    split <;> norm_num
  have h₂ := Finset.expect_le_expect (s:=Finset.univ) (fun x _ => h₁ x)
  have he : (𝔼 x, Z (x+h)) = mass P :=
    Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,he,Fintype.expect_const] at h₂
  change mass P + mass P ≤ mass (diff P h) + 1 at h₂
  linarith

lemma support_minimum (hp : Poly c P) (hn : ∃ x, P x ≠ 0) :
    (1/2:ℝ)^c ≤ 1 - mass P := by
  induction c generalizing P with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    rw [Poly] at hp
    have hv (y) : P y ≠ 0 := by rwa [hp y x]
    simp [mass,hv]
  | succ c ih =>
    by_cases h : ∃ x, P x = 0
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,hy⟩ := hn
      have hu : diff P (y-x) x ≠ 0 := by simpa [diff,hx] using hy
      have hh := (ih (poly_succ.mp hp _) ⟨x,hu⟩).trans (support_budget _ _)
      rw [pow_succ]
      linarith
    push Not at h
    have hu := pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (n:=c+1)
    simpa [mass,h] using hu

theorem motion_gap {r : ℝ} (hr : r ∈ fixed (n+1) (n+1+c)) (hn : r ≠ 1) :
    (1/2:ℝ)^c ≤ 1-r := by
  obtain ⟨X,A,P,hp,rfl⟩ := fixed_upper _ _ hr
  apply support_minimum hp
  by_contra! h
  exact hn (by simp [mass,h])

#print axioms motion_gap

end NilpotentSystems
