import SimilarityDimension.Super
import SimilarityDimension.Stationary

/-! Iterating the fixed point equation through any prescribed number of letters. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open MeasureTheory Filter Topology
variable {Ω E : Type*} {n : ℕ}

def roll (F : Ω → E → E) (w : W Ω n) (z : E) := (List.ofFn w).foldr F z

lemma roll_cons (F : Ω → E → E) (a : Ω) (w : W Ω n) (z : E) :
    roll F (prepend a w) z = F a (roll F w z) := by simp [roll,List.ofFn_succ,prepend]

variable [MeasurableSpace E] {F : Ω → E → E}

lemma roll_meas (h : ∀ a, Measurable (F a)) (w : W Ω n) : Measurable (roll F w) := by
  induction n with
  | zero => simpa [roll] using (measurable_id : Measurable (id : E → E))
  | succ n ih =>
    let v (i : Fin n) := w i.succ
    have he : roll F w = (F (w 0)) ∘ (roll F v) := by
      ext z
      simp [roll,List.ofFn_succ,v]
    rw [he]
    exact (h _).comp (ih _)

variable [Fintype Ω]

def Balance (μ : Measure E) (κ : Law Ω) (F : Ω → E → E) : Prop :=
  ∀ S : Set E, MeasurableSet S → μ.real S = mean κ (fun a => μ.real (F a ⁻¹' S))

lemma Balance.rolls {μ : Measure E} {κ : Law Ω} (hf : ∀ a, Measurable (F a))
    (h : Balance μ κ F) (n : ℕ) : Balance μ (words κ n) (roll F) := by
  intro S hS
  induction n generalizing S with
  | zero =>
    have he (w : W Ω 0) : roll F w = id := by ext z; simp [roll]
    simp [he]
  | succ n ih =>
    rw [mean_cons,h S hS]
    refine mean_eq _ fun a _ => ?_
    rw [ih _ (hf a hS)]
    have he (w : W Ω n) : roll F (prepend a w) ⁻¹' S = roll F w ⁻¹' (F a ⁻¹' S) := by
      ext z
      simp only [Set.mem_preimage,roll_cons]
    simp only [he]


variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

lemma letter_balance : Balance D.measure D.μ D.letter := by
  intro S hS
  change (D.measure S).toReal = _
  have ht := congrArg (fun ν : Measure E => ν S) D.fixed_point
  simp only [Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul, tsum_fintype] at ht
  rw [ht, ENNReal.toReal_sum]
  · refine sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (D.μ.nn a),
      Measure.map_apply (D.letter_continuous a).measurable hS]
    rfl
  · exact fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)


end SIFS

end SimilarityDimension
