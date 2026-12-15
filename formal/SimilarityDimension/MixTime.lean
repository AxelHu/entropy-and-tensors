import SimilarityDimension.Panels

/-! A sublinear number of blocks suffices for every polynomial precision in Haar energy. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Filter Topology Real


def mixTime (t : ℝ) : ℕ := ⌈exp (t/2)⌉₊

lemma exp_dominates (C : ℝ) : ∀ᶠ t : ℝ in atTop, C*t ≤ exp (t/4) := by
  filter_upwards [eventually_ge_atTop (64*C),eventually_ge_atTop 0] with t ht hp
  have h : t/8 ≤ exp (t/8) := by linarith [add_one_le_exp (t/8)]
  have he := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (exp _),←exp_add,show t/8+t/8=t/4 by ring] at he
  nlinarith only [he,mul_le_mul_of_nonneg_right ht hp]

lemma mix_power {C c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    ∀ᶠ t : ℝ in atTop, (1-c*exp (-(t/4)))^(mixTime t) ≤ exp (-(C*t)) := by
  filter_upwards [exp_dominates (C/c),eventually_ge_atTop 0] with t ht hp
  let a := c*exp (-(t/4))
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1 := (mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans hc'
  have h1 : C*t ≤ c*exp (t/4) := by
    rw [div_mul_eq_mul_div] at ht
    exact (div_le_iff₀ hc).mp ht |>.trans_eq (mul_comm _ _)
  have he : C*t ≤ (mixTime t:ℝ)*a := by
    refine h1.trans (le_trans (b:=exp (t/2)*a) ?_
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) ha.le))
    rw [show t/2=t/4+t/4 by ring,Real.exp_add]
    unfold a
    rw [exp_neg]
    exact le_of_eq (by have := exp_pos (t/4); field_simp)
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hb)
    (show 1-a ≤ exp (-a) by linarith [add_one_le_exp (-a)]) (mixTime t)).trans ?_
  rw [←exp_nat_mul,exp_le_exp,mul_neg]
  exact neg_le_neg he

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Metric MeasureTheory Real Filter Topology
variable {b : ℕ} {f : Spin E → ℝ} {B L δ : ℝ}

variable [FiniteDimensional ℝ E]


theorem tint_fast (U : Hub D.K) [CompactSpace U.H] {P C : ℝ} (hp : 0 < P) (hC : 0 < C) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ t : ℝ in atTop, ∀ f : Spin E → ℝ,
      StepLip (exp (P*t)) f → (∀ x, |f x| ≤ 1) →
      D.tint (removeH U.H f) b (mixTime t) ≤ 12*exp (-(C*t)) := by
  obtain ⟨b,B,hb,hB,hn⟩ := D.power_net U (add_pos hp hC) (by norm_num : (0:ℝ) < 1/8)
  let c := 1/(1+D.penalty b * B^2)
  have hd := D.penalty_pos b
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := by unfold c;rw [div_le_iff₀ (by positivity)];nlinarith
  refine ⟨b,hb,?_⟩
  filter_upwards [mix_power (C:=C) hc hc',eventually_ge_atTop 0] with t ht he
  intro f hf h
  have hr : ∀ x, |removeH U.H f x| ≤ 2 := fun x =>
    (abs_sub _ _).trans ((add_le_add (h x) (avgH_range hf.cont h x)).trans (by norm_num))
  have hl := energy_bound (hf.remove (H:=U.H)).cont hr
  have hk : c*exp (-(t/4)) ≤ 1 :=
    (mul_le_of_le_one_right hc.le (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans hc'
  have ha : c*exp (-(t/4)) * (D.penalty b * (B*exp (1/8*t))^2) ≤ 1 := by
    rw [mul_pow,←Real.exp_nat_mul,show (2:ℕ) * (1/8*t:ℝ) = t/4 by norm_num;ring,Real.exp_neg]
    unfold c
    have := exp_pos (t/4)
    field_simp
    linarith
  have hq := D.tint_iterate (hf.remove (H:=U.H)) (remove_centered U.h_normal hf)
    (hn t he) (by positivity) (exp_pos _).le (by positivity)
    (by positivity : 0 < c*exp (-(t/4))) hk ha (mixTime t)
  have h0 := mul_le_mul ht hl (energy_nn _) (exp_pos _).le
  have h1 : 2*exp (P*t)*exp (-((P+C)*t)) = 2*exp (-(C*t)) := by
    rw [mul_assoc,←exp_add]; congr 2; ring
  rw [h1] at hq
  have he' := exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ C*t by positivity))
  nlinarith only [h0,hq,mul_le_of_le_one_right (exp_pos (-(C*t))).le he']

end SIFS

end SimilarityDimension
