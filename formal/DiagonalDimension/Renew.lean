import DiagonalDimension.Lead

/-! Cylinder uniqueness yields the exact first-digit decomposition of the infinite product. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

variable [MeasurableSpace A] (μ : Law A)

def renew : Measure (ℕ → A) :=
  Measure.sum (fun a => ENNReal.ofReal (μ.p a) • (letters μ).map (lead a))

lemma renew_box (U : Finset ℕ) (t : ℕ → Set A) (ht : ∀ i, MeasurableSet (t i)) :
    renew μ (Set.pi (↑U : Set ℕ) t) = ∏ j ∈ U, digitLaw μ (t j) := by
  let V := if 0 ∈ U then t 0 else Set.univ
  let p := ∏ i ∈ peel U, digitLaw μ (t (i+1))
  have hm : MeasurableSet V := by unfold V; split; exact ht _; exact .univ
  have hu : MeasurableSet (Set.pi (↑U : Set ℕ) t) :=
    MeasurableSet.pi (countable_toSet _) (fun i _ => ht i)
  have h₁ : (if 0 ∈ U then digitLaw μ (t 0) else 1) = digitLaw μ V := by
    by_cases h : 0 ∈ U <;> simp [V,h]
  rw [renew,Measure.sum_apply _ hu,tsum_fintype,peel_prod (fun j => digitLaw μ (t j)),
    h₁,digitLaw,Measure.sum_apply _ hm,tsum_fintype,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Measure.smul_apply,Measure.map_apply (measurable_lead _) hu,
    lead_box,Measure.smul_apply,Measure.dirac_apply' _ hm,smul_eq_mul,smul_eq_mul]
  by_cases ha : a ∈ V
  · have he : letters μ (Set.pi (↑(peel U) : Set ℕ) (fun i => t (i+1))) = p :=
      Measure.infinitePi_pi _ (fun _ _ => ht _)
    rw [if_pos ha,Set.indicator_of_mem ha,Pi.one_apply,mul_one,he]
    rfl
  rw [if_neg ha,measure_empty,Set.indicator_of_notMem ha,mul_zero,zero_mul]

lemma renew_eq : renew μ = letters μ :=
  Measure.eq_infinitePi _ (fun s t ht => renew_box μ s t ht)

end DiagonalDimension
