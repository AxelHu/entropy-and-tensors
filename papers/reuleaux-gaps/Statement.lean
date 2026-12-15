import ReuleauxGaps

/-! Independent real-variable statements. Only standard Mathlib notions and
the elementary formulas introduced here occur in the hypotheses. -/
noncomputable section
open MeasureTheory Set Real
namespace CheckReuleauxGaps

def l := π / 3
def arc : Set ℝ := Ioo 0 (l/2)
def small : Set ℝ := Ioo 0 0.002
def chord (x : ℝ) := 2*sin (x/2)
def k (s t : ℝ) :=
  chord t ^ 2 * sin (l-t/2)^2 /
    (√(chord t ^ 2 + chord (l-t) * chord s * chord (s+t)))^3
def kernel (s t : ℝ) := (k s t + k (l-s) t + k s (l-t) + k (l-s) (l-t))/2
def relative (P : ℝ → ℝ) (s t : ℝ) := (kernel 0 t-kernel s t)/(s*P t)

-- This first assertion uses no numerical certificate.
theorem obstruction (f : ℝ → ℝ) (hc : ContinuousOn f small)
    (hi : ∀ s ∈ small, IntegrableOn (fun t => kernel s t*f t) arc)
    (he : ∀ s ∈ small, f s + (∫ t in arc, kernel s t*f t) = 1)
    (hp : ∀ t ∈ arc, 0 ≤ f t) : False :=
  ReuleauxGaps.no_positive_density hc hi he hp

-- The hypotheses on P and relative P here are supplied by the separate
-- interval certificate and Taylor argument in §6. The conclusion does
-- not require any assumption on the rate, or existence, of a corner limit.
theorem both_signs (f P : ℝ → ℝ)
    (hm : Measurable f) (hf : IntegrableOn f arc) (hc : ContinuousOn f small)
    (hp : Measurable P) (hb : ∀ s ∈ arc, 1/5 ≤ s^2*P s ∧ s^2*P s ≤ 3/5)
    (ha : ∀ s ∈ arc, ∀ t ∈ arc, s ≤ t →
      (-(5/4)*(s/t) ≤ relative P s t - 1 ∧ relative P s t - 1 ≤ 1/2 * (s/t)) ∧
      (0 ≤ relative P t s ∧ relative P t s ≤ s/t))
    (hi : ∀ s ∈ arc, IntegrableOn (fun t => kernel s t*f t) arc)
    (he : ∀ s ∈ arc, f s + (∫ t in arc, kernel s t*f t) = 1)
    {b : ℝ} (hv : 0 < b) :
    (∃ s ∈ Ioo 0 b, 0 < f s) ∧ ∃ s ∈ Ioo 0 b, f s < 0 :=
  ReuleauxGaps.oscillation hm hf hc hp hb ha hi he hv

#print axioms obstruction
#print axioms both_signs
