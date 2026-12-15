import NilpotentSystems.Agreements

/-! Conjugating a fixed element spends one layer. Nonempty incidences may be centered at a conjugate. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {G : Type} [Group G] [Fintype G] {n c : ℕ}

theorem fiber_comm (hc : lowerCentralSeries G (n+c) = ⊥)
    {a : G} (ha : a ∈ layer G n) (K : Subgroup G) :
    chance K (fun x : G => ⁅x,a⁆) ∈ actualMass c := by
  apply via_grid hc
  intro J _ Q hQ
  have h : Expr (fun _ : J => 1) n (fun _ => a) := by
    simpa using Expr.letter (w:=fun _ : J => 1) (d:=n) (a:=a)
      (show a ∈ layer G (n+0) from ha) (Token.const 1)
  have e : Expr (fun _ : J => 1) n (fun z => ⁅Q z,a⁆) := by
    rw [← Nat.zero_add n]
    exact hQ.bracket h
  exact weighted_incidence hc K e (fun z =>
    layer_bracket G n 1 (by rw [Subgroup.commutator_comm];exact
      commutator_mem_commutator (mem_top _) ha))

lemma zero (c : ℕ) : (0:ℝ) ∈ actualMass c := by
  refine ⟨{obj:=ZMod 2},{obj:=ZMod 2},fun _ => 1,poly_const _ _,?_⟩
  change mass (fun _ : ZMod 2 => (1:ZMod 2)) = 0
  simp [mass]

omit [Fintype G] in
lemma conjugate_layer {a : G} (ha : a ∈ layer G n) (g : G) : g*a*g⁻¹ ∈ layer G n :=
  (inferInstance : (layer G n).Normal).conj_mem a ha g

theorem conjugate_mass (hc : lowerCentralSeries G (n+c) = ⊥)
    {a : G} (ha : a ∈ layer G n) (K : Subgroup G) :
    chance K (fun x => x*a*x⁻¹) ∈ actualMass c := by
  by_cases h : ∃ g, g*a*g⁻¹ ∈ K
  · obtain ⟨g,hg⟩ := h
    have he : chance K (fun x : G => ⁅x,g*a*g⁻¹⁆) = chance K (fun x => x*a*x⁻¹) := by
      apply Fintype.expect_equiv (Equiv.mulRight g)
      intro x
      simp only [commutatorElement_def,K.mul_mem_cancel_right (inv_mem hg)]
      simp [mul_assoc]
    rw [←he]
    exact fiber_comm hc (conjugate_layer ha g) K
  push Not at h
  simpa [chance,h] using zero c

#print axioms conjugate_mass

end NilpotentSystems
