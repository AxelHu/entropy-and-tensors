import SlitRendezvous.Moment

/-! A signed system of central and endpoint equations with no averaging over the six gaps. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1000000
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]


variable {Y : Type*} [MeasurableSpace Y]
variable {m : Measure Ω} {n : Measure Y}
variable {L b c : ℝ} {q : Charges}

/-- The space with measure m consists of the three full arcs.
The measure n is the total variation on their central intervals.
The sign of that central perturbation is included in the signed columns.
The singular cross-arc density S i is the contribution per unit mass
of the point at b on half-arc i. The aperture w i is the sine weight
on gap i, zero elsewhere; χ selects the central intervals. -/
structure Recovery (m : Measure Ω) (n : Measure Y)
    (L b c : ℝ) (q : Charges) where
  v : Triple
  vertex : ContactVertices n b q v
  smooth : Regular m n L b q v
  S : Fin 6 → Ω → ℝ
  χ : Ω → ℝ
  w : Fin 6 → Ω → ℝ
  hS : ∀ i, Integrable (S i) m
  hc : Measurable χ
  hw : ∀ i, Measurable (w i)
  bound : ∀ x, |χ x| ≤ 1
  gap : ∀ x, |envelope w x| ≤ c/2
  col₁ : ∀ i, mass m (weighted χ (S i)) ≤ 21/100 * b^2 / c^2
  col₂ : ∀ i, mass m (weighted (envelope w) (S i)) ≤ 21/100*b
  central : n.real univ = mass m (weighted χ (fun x => smooth.field x + finiteSum S q x))
  endpoint : ∀ i, -Real.sin (b/2)*q i =
    ∫ x, w i x * (smooth.field x + finiteSum S q x) ∂m

namespace Recovery
variable [IsFiniteMeasure m] [IsFiniteMeasure n]
variable (r : Recovery m n L b c q)

lemma central_bound :
    n.real univ ≤ mass m r.smooth.field + (21/100*b^2/c^2)*weight q := by
  have h := weighted_finite r.smooth.integrable r.hc r.bound q r.hS r.col₁
  rw [← r.central,one_mul] at h
  exact h

lemma endpoint_bound : |Real.sin (b/2)| * weight q ≤
    c/2 * mass m r.smooth.field + 21/100*b*weight q := by
  have h := weighted_finite r.smooth.integrable (envelope_meas r.hw) r.gap q r.hS r.col₂
  have hh := moment_cost (r.smooth.integrable.add (finiteSum_integ q r.hS)) r.hw r.gap
  have h₁ := (show weight (fun i => ∫ x, r.w i x *
       (r.smooth.field x + finiteSum r.S q x) ∂m) ≤ _ from hh).trans h
  simp_rw [← r.endpoint] at h₁
  rw [weight_scalar,abs_neg] at h₁
  exact h₁

end Recovery
