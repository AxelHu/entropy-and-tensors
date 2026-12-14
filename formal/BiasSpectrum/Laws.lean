import BiasSpectrum.Joint
import BiasSpectrum.Replacement
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Normed.Group.Constructions

/-! Fourier coordinates of probability laws on finite abelian groups. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical

abbrev Law (A : Type*) [AddCommGroup A] := AddChar A ℂ → ℂ
variable {A U V : Type*} [AddCommGroup A] [AddCommGroup U] [AddCommGroup V]

def law [Fintype U] (f : U → A) : Law A := fun χ => mean χ f

def independent [Fintype U] : Law U := law (id : U → U)

def below (μ ν : Law A) : Prop := ∀ χ, ‖μ χ‖ ≤ ‖ν χ‖

lemma closed_above (μ : Law A) : IsClosed {ν | below μ ν} := by
  simp only [below, setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _).norm

lemma independent_apply [Fintype U] (χ : AddChar U ℂ) :
    independent χ = if χ = 0 then 1 else 0 := AddChar.expect_eq_ite χ

lemma law_zero [Fintype U] (f : U → A) : law f 0 = 1 := by
  simp [law,mean]

lemma law_le [Fintype U] [Finite A] (f : U → A) (χ : AddChar A ℂ) :
    ‖law f χ‖ ≤ 1 := by
  unfold law mean
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  simp [AddChar.norm_apply]

def transport [Fintype V] (P : V → A) (μ : Law V) : Law A := fun χ =>
  ∑ ψ : AddChar V ℂ, (AddChar.complexBasis V).repr (fun x => χ (P x)) ψ * μ ψ

lemma transport_continuous [Fintype V] (P : V → A) : Continuous (transport P) := by
  apply continuous_pi
  intro χ
  exact continuous_finset_sum _ (fun ψ _ => continuous_const.mul (continuous_apply ψ))

omit [AddCommGroup U] in
lemma transport_law [Fintype U] [Fintype V] (P : V → A) (F : U → V) :
    transport P (law F) = law (fun x => P (F x)) := by
  funext χ
  unfold transport law mean
  simp only [Finset.mul_expect]
  rw [←Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  have h := congrFun ((AddChar.complexBasis V).sum_repr (fun v => χ (P v))) (F x)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,AddChar.complexBasis_apply] using h

omit [AddCommGroup U] [AddCommGroup V] in
lemma law_product [Fintype U] [Fintype V] (F : U → A) (G : V → A) :
    law (fun x : U × V => F x.1 + G x.2) = law F * law G := by
  funext χ
  simp only [law,mean,prod_mean,Pi.mul_apply,AddChar.map_add_eq_mul,Fintype.expect_mul_expect]

lemma eval_law {T : Type*} [Fintype A] [Fintype T] (D : T → A) (f : A → ℂ) :
    (𝔼 x, f (D x)) = ∑ χ, (AddChar.complexBasis A).repr f χ * law D χ := by
  unfold law mean
  simp only [Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_congr rfl
  intro x _
  have h := congrFun ((AddChar.complexBasis A).sum_repr f) (D x)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,AddChar.complexBasis_apply] using h.symm

omit [AddCommGroup U] [AddCommGroup V] in
lemma law_injective [Fintype U] [Fintype V] [Fintype A] {F : U → A} {G : V → A}
    (he : law F = law G) (f : A → ℂ) : (𝔼 x, f (F x)) = 𝔼 x, f (G x) := by
  rw [eval_law F,eval_law G,he]

section
variable {κ : Type*} [DecidableEq κ] [Fintype κ]
  {H : Slot κ → Type*} [∀ s, AddCommGroup (H s)] [∀ s, Fintype (H s)]

/-- Any realization outside a neighborhood of the independent law
has a single, uniformly biased character on one of its atoms. -/
theorem away_from_center (P : (∀ s, H s) → A) {O : Set (Law A)}
    (ho : O ∈ 𝓝 (law P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {X : κ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
      {F : ∀ s, (∀ i, X i) → H s}, Realizes F →
      law (fun x => P (assemble F x)) ∉ O →
      ∃ s, ∃ ψ : AddChar (H s) ℂ, ψ ≠ 0 ∧ ε ≤ bias ψ (F s) := by
  have h₀ : transport P independent = law P := transport_law P id
  have h : transport P ⁻¹' O ∈ 𝓝 independent := (transport_continuous P).continuousAt
    (by rw [h₀];exact ho)
  obtain ⟨ε,hε,h'⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨ε,hε,?_⟩
  intro X _ _ F hf hne
  have he : ¬dist (law (assemble F)) independent < ε := by
    intro hm
    exact hne (by rw [← transport_law];exact h' hm)
  rw [dist_pi_lt_iff hε] at he
  push Not at he
  obtain ⟨χ,hχ⟩ := he
  have hn : χ ≠ 0 := by
    rintro rfl
    simp [law_zero,independent_apply] at hχ
    exact hε.not_ge hχ
  rw [independent_apply,if_neg hn,dist_zero_right] at hχ
  obtain ⟨s,ψ,hψ,hb⟩ := joint hf hn
  exact ⟨s,ψ,hψ,hχ.trans hb⟩
end

#print axioms away_from_center

end
end BiasSpectrum
