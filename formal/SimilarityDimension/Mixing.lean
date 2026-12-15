import SimilarityDimension.ScalarCompare

/-! Uniform rotation comparison with any polynomial accuracy and an exact scalar observation. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real Topology Filter

lemma mixTime_le {t : ℝ} (ht : 0 ≤ t) : (mixTime t:ℝ) ≤ 2*exp (t/2) :=
  (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith [one_le_exp (by positivity : 0 ≤ t/2)])

lemma small_mixTime (b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ t : ℝ in atTop, (mixTime t:ℝ)*b + 1 ≤ exp t := by
  filter_upwards [eventually_ge_atTop (4*b+2)] with t ht
  have hh : 0 ≤ t := by linarith
  have he : 2*b+1 ≤ exp (t/2) := by linarith [add_one_le_exp (t/2)]
  have h1 := mul_le_mul_of_nonneg_right (mixTime_le hh) hb
  have h2 := mul_le_mul_of_nonneg_left he (exp_pos (t/2)).le
  rw [←exp_add,show t/2+t/2=t by ring] at h2
  linarith only [h1,h2,he,hb]


variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Metric MeasureTheory Real Filter Topology
variable {b : ℕ} {f : Spin E → ℝ} {B L δ : ℝ}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma Compares.weaken {H : Subgroup (Spin E)} {L' δ' : ℝ}
    (h : D.Compares H b L δ) (hL : L' ≤ L) (hd : δ ≤ δ') : D.Compares H b L' δ' := by
  intro F hf hb u hu
  refine (h F ?_ hb u hu).trans (add_le_add le_rfl hd)
  exact fun x a b => (hf x a b).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)

theorem mixing (U : Hub D.K) {P C : ℝ} (hp : 0 < P) (hC : 0 < C) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ t : ℝ in atTop,
      D.Compares U.H (mixTime t*b) (exp (P*t)) (exp (-(C*t))) := by
  letI : CompactSpace U.H := isCompact_iff_compactSpace.mp U.h_closed.isCompact
  let M := C + Fintype.card A + 1
  obtain ⟨b,hb,ht⟩ := D.blocks_uniform U hp (by unfold M; positivity : 0 < M)
  refine ⟨b,hb,?_⟩
  filter_upwards [ht,small_mixTime b (Nat.cast_nonneg _),eventually_ge_atTop 16] with t ht hm he
  refine Compares.weaken D (D.scalar_compare U (by positivity) ht) le_rfl ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm (Fintype.card A))
    (by positivity)).trans ?_
  rw [←exp_nat_mul,←mul_assoc (2:ℝ)]
  have hu : (2:ℝ)*8 ≤ exp t := by linarith [add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    (exp_pos _).le).trans_eq ?_
  rw [←exp_add,←exp_add]; unfold M; congr 1;ring

end SIFS

end SimilarityDimension
