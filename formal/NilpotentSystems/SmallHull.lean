import NilpotentSystems.Readout
import NilpotentSystems.SmallAction

/-! In the low-motion range all conjugates commute; both the generating element and its translation action have exponent dividing six. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum

variable {G Y : Type} [Group G] [Fintype G] [Fintype Y] [Nonempty Y]
  [MulAction G Y] [MulAction.IsPretransitive G Y] [FaithfulSMul G Y]
  {a : G} {n c : ℕ}

theorem six_at_point (hc : lowerCentralSeries G (n+1+(c+2)) = ⊥)
    (ha : a ∈ layer G (n+1)) (hs : 1 - ratio Y a < (1/2:ℝ)^(c+1)) (y : Y) :
    a^6 ∈ MulAction.stabilizer G y ∧ ∀ g : G, ⁅g^6,a⁆ ∈ MulAction.stabilizer G y := by
  let K := MulAction.stabilizer G y
  letI : Fintype (Base G) := Fintype.ofSurjective ab ab_surj
  have hs' : Safe a := small_central hc ha hs
  obtain ⟨A,_,φ,P,hr,hk,he,hp⟩ := hs'.code hc ha K
  have hm : mass P = ratio Y a := by
    rw [mass,← base_uniform,ratio_orbit y]
    apply Finset.expect_congr rfl
    intro g _
    simp only [he,hk _ (hull_conj _ _),K]
    split_ifs <;> rfl
  obtain ⟨hu,hv⟩ := sparse_six hp (by rwa [hm])
  have h₀ : P 0 = φ a := by simpa [ab] using he 1
  constructor
  · apply (hk _ (pow_mem (hull_mem a) 6)).mp
    rw [hr.pow (hull_mem a),← h₀,hu]
  · intro g
    change g^6*a*(g^6)⁻¹*a⁻¹ ∈ K
    apply (hk _ (mul_mem (hull_conj _ _) (inv_mem (hull_mem a)))).mp
    rw [hr.sub (hull_conj _ _) (hull_mem a),←he,←h₀,sub_eq_zero]
    rw [show ab (g^6) = (6:ℕ) • ab g by simp [ab]]
    simpa using hv (ab g) 0

theorem small_hull (hc : lowerCentralSeries G (n+1+(c+2)) = ⊥)
    (ha : a ∈ layer G (n+1)) (hs : 1 - ratio Y a < (1/2:ℝ)^(c+1)) :
    ⁅hull a,hull a⁆ = ⊥ ∧ a^6 = 1 ∧ ∀ g : G, ⁅g^6,a⁆ = 1 := by
  refine ⟨Safe.abelian (small_central hc ha hs),?_,?_⟩
  · apply FaithfulSMul.eq_of_smul_eq_smul (α:=Y)
    intro y
    rw [one_smul]
    exact (six_at_point hc ha hs y).1
  intro g
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=Y)
  intro y
  rw [one_smul]
  exact (six_at_point hc ha hs y).2 g

#print axioms small_hull

end NilpotentSystems
