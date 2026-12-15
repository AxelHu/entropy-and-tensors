import NilpotentSystems.Integration

/-! The complete dyadic family just below twice the minimum: all its values occur. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum BiasSpectrum

abbrev Binary (j : ℕ) := Fin j → ZMod 2

variable {X : Type} [AddCommGroup X] [Fintype X] {c j : ℕ} {P : X → Binary j}

def gate (P : X → Binary j) (z : X × ZMod 2) : Binary j :=
  fun i => P z.1 i * z.2

omit [Fintype X] in
lemma gate_poly (hp : Poly c P) : Poly (c+1) (gate P) := by
  apply poly_pi.mpr
  intro i
  exact product ((poly_pi.mp hp i).pull (AddMonoidHom.fst X (ZMod 2)))
    (poly_additive 0 (AddMonoidHom.snd X (ZMod 2)))

lemma gate_mass (P : X → Binary j) : 1 - mass (gate P) = 1/2 * (1 - mass P) := by
  have hh (x : X) : (𝔼 y : ZMod 2, @ite ℝ (gate P (x,y) = 0) (Classical.propDecidable _) 1 0) =
      (1 + (@ite ℝ (P x = 0) (Classical.propDecidable _) 1 0)) * (1/2) := by
    have h₀ : gate P (x,0) = 0 := by ext; simp [gate]
    have h₁ : gate P (x,1) = P x := by ext; simp [gate]
    rw [Fintype.expect_eq_sum_div_card,show Finset.univ = ({0,1} : Finset (ZMod 2)) by decide]
    rw [Finset.sum_insert (by simp),Finset.sum_singleton]
    simp [h₀,h₁,ZMod.card,div_eq_mul_inv]
  rw [mass,prod_real]
  change 1 - (𝔼 x, 𝔼 y, @ite ℝ (gate P (x,y) = 0) (Classical.propDecidable _) 1 0) = _
  simp only [hh]
  rw [← Finset.expect_mul,Finset.expect_add_distrib,Fintype.expect_const,mass]
  ring

lemma dyadic_seed (j : ℕ) :
    mass (id : Binary j → Binary j) = (1/2:ℝ)^j := by
  rw [mass,Fintype.expect_eq_sum_div_card,Finset.sum_eq_single (0 : Binary j)]
  · simp [Binary,ZMod.card]
  · intro x _ hx;simp [hx]
  · simp

lemma dyadic_model (c j : ℕ) :
    ∃ (B : Alphabet) (P : B.obj → Binary j), Poly (c+1) P ∧
      1 - mass P = (1/2:ℝ)^c * (1 - (1/2:ℝ)^j) := by
  induction c with
  | zero =>
    refine ⟨{obj:=Binary j},id,poly_additive 0 (AddMonoidHom.id _),?_⟩
    rw [dyadic_seed,pow_zero,one_mul]
  | succ c ih =>
    obtain ⟨B,P,hp,he⟩ := ih
    refine ⟨{obj:=B.obj × ZMod 2},gate P,gate_poly hp,?_⟩
    rw [gate_mass,he,pow_succ]
    ring

theorem dyadic_attained (n c j : ℕ) :
    1 - (1/2:ℝ)^c * (1 - (1/2:ℝ)^j) ∈ restricted n (n+1+(c+1)) := by
  obtain ⟨B,P,hp,he⟩ := dyadic_model c j
  exact fixed_lower _ _ ⟨B,{obj:=Binary j},P,hp,by linarith⟩

#print axioms dyadic_attained

end NilpotentSystems
