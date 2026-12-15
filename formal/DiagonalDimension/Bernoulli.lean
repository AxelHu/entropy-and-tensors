import DiagonalDimension.Coding
import Mathlib.Probability.ProductMeasure

/-! Infinite iid letters with the prescribed exact finite word law. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

variable [MeasurableSpace A] (μ : Law A)

def digitLaw : Measure A :=
  Measure.sum (fun a => ENNReal.ofReal (μ.p a) • Measure.dirac a)

instance digitLaw_prob : IsProbabilityMeasure (digitLaw μ) := by
  constructor
  rw [digitLaw,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => μ.nn i),μ.total,ENNReal.ofReal_one]

def letters : Measure (ℕ → A) := Measure.infinitePi (fun _ : ℕ => digitLaw μ)
instance letters_prob : IsProbabilityMeasure (letters μ) := by unfold letters; infer_instance

variable [MeasurableSingletonClass A]

lemma digitLaw_single (a : A) : digitLaw μ {a} = ENNReal.ofReal (μ.p a) := by
  rw [digitLaw,Measure.sum_apply _ (measurableSet_singleton a),tsum_fintype]
  simp only [Measure.smul_apply,Measure.dirac_apply,Set.indicator,Set.mem_singleton_iff,
    Pi.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem cylinder_law (w : W A n) :
    (letters μ).real {ω | initial n ω = w} = (words μ n).p w := by
  let S (j : ℕ) := if h : j < n then {w ⟨j,h⟩} else (∅ : Set A)
  have hS : ∀ j ∈ range n, MeasurableSet (S j) := by
    intro j hj
    rw [show S j = {w ⟨j,mem_range.mp hj⟩} from dif_pos (mem_range.mp hj)]
    exact measurableSet_singleton _
  have he : {ω | initial n ω = w} = Set.pi (↑(range n) : Set ℕ) S := by
    ext ω
    change initial n ω = w ↔ ∀ j ∈ (↑(range n) : Set ℕ), ω j ∈ S j
    constructor
    · intro h j hj
      have hj' := mem_range.mp hj
      simpa [S,hj',initial] using congrFun h ⟨j,hj'⟩
    · intro h
      funext j
      simpa [S,initial] using h j.val (mem_range.mpr j.isLt)
  rw [he,measureReal_def,letters,Measure.infinitePi_pi _ hS,ENNReal.toReal_prod,
    ←Fin.prod_univ_eq_prod_range (fun j => (digitLaw μ (S j)).toReal)]
  change _ = ∏ j, μ.p (w j)
  exact prod_congr rfl fun j _ => by simp [S,digitLaw_single,ENNReal.toReal_ofReal (μ.nn _)]

end DiagonalDimension
