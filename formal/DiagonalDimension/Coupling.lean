import DiagonalDimension.FiniteDimensions
import DiagonalDimension.AverageEvents

/-! A distribution-free tube coupling inherited by every superletter grouping. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] {R : ℕ} {ν : Measure (I → ℝ)}

def tube (R : ℕ) (l b : I → ℝ) : Set (I → ℝ) :=
  {z | ∀ i, |z i-b i| ≤ (R:ℝ)*|l i|}

def sees (R : ℕ) (E : Set (I → ℝ)) (l b : I → ℝ) : Prop :=
  ∃ z ∈ E, z ∈ tube R l b

def pulse (R : ℕ) (E : Set (I → ℝ)) (l b : I → ℝ) : ℝ :=
  if sees R E l b then 1 else 0

/-- Outer masses are bounded by the finite prefix weights of all tubes meeting a set. -/
def Coupled (R : ℕ) (ν : Measure (I → ℝ)) : Prop :=
  ∀ n : ℕ, ∀ E, ν.real E ≤ mean (D.law n) (D.pairEval (pulse R E))

variable {D} (H : D.Coupled R ν)
include H

lemma Coupled.grouped (hm : 0 < m) : (D.group hm).Coupled R ν := by
  intro n E
  rw [D.group_law hm]
  exact H _ _

omit [Fintype I]

lemma Coupled.split (U : Finset (W A n)) (E : Set (I → ℝ)) (P : W A n → Prop)
    (h : ∀ x ∈ U, ∀ z ∈ E, z ∈ tube R (D.L x) (D.B x) → P x) :
    ν.real E ≤ lost (D.law n) U + (D.law n).mass (U.filter P) := by
  refine (H n E).trans ?_
  have he (V : Finset (W A n)) : (D.law n).mass V =
      ∑ x, if x ∈ V then (D.law n).p x else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,mass]
  rw [lost_eq,he,he,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hp := (D.law n).nn x
  by_cases hU : x ∈ U
  · by_cases hm : sees R E (D.L x) (D.B x)
    · obtain ⟨z,hz,ht⟩ := hm
      simp [hU,h x hU z hz ht,pairEval,pulse,show sees R E (D.L x) (D.B x) from ⟨z,hz,ht⟩]
    simp [hU,pairEval,pulse,hm]
    split <;> simp [hp]
  simp [hU,pairEval,pulse]
  split <;> simp [hp]

lemma Coupled.outside (U : Finset (W A n)) (E : Set (I → ℝ))
    (h : ∀ x ∈ U, ∀ z ∈ E, z ∈ tube R (D.L x) (D.B x) → False) :
    ν.real E ≤ lost (D.law n) U := by
  simpa [mass] using H.split U E (fun _ => False) h

end DIFS

end DiagonalDimension
