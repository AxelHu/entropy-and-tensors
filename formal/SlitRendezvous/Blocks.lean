import SlitRendezvous.Norm
import SlitRendezvous.Vertex

/-! Separate the regular cross-arc contribution, the opposite contacts and the singular columns. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1000000
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω]


variable {Y : Type*} [MeasurableSpace Y]

structure Regular (m : Measure Ω) (n : Measure Y)
    (L b : ℝ) (q : Charges) (v : Triple) where
  central : Y → Ω → ℝ
  opposite : Fin 3 → Ω → ℝ
  error : Fin 6 → Ω → ℝ
  hi : Integrable (Function.uncurry central) (n.prod m)
  hj : ∀ i, Integrable (opposite i) m
  hk : ∀ i, Integrable (error i) m
  hc : ∀ y, mass m (central y) ≤ 2/3
  ho : ∀ i, mass m (opposite i) ≤ L/8
  he : ∀ i, mass m (error i) ≤ L*b

namespace Regular
variable {m : Measure Ω} {n : Measure Y} [IsFiniteMeasure m] [IsFiniteMeasure n]
variable {L b : ℝ} {q : Charges} {v : Triple}
variable (r : Regular m n L b q v)

def field (x : Ω) := kernelSum n r.central x +
  finiteSum r.opposite v x + finiteSum r.error q x

lemma integrable : Integrable r.field m :=
  (r.hi.integral_prod_right.add (finiteSum_integ v r.hj)).add (finiteSum_integ q r.hk)

theorem bound : mass m r.field ≤ 2/3*n.real univ + L/8*weight v + L*b*weight q := by
  apply (mass_add (r.hi.integral_prod_right.add (finiteSum_integ v r.hj))
    (finiteSum_integ q r.hk)).trans
  exact add_le_add ((mass_add r.hi.integral_prod_right (finiteSum_integ v r.hj)).trans
    (add_le_add (kernel_mass r.hi r.hc) (finiteSum_mass v r.hj r.ho)))
    (finiteSum_mass q r.hk r.he)

end Regular

def weighted (f g : Ω → ℝ) (x : Ω) := f x * g x

lemma weighted_solution {m : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f m) (hg : Measurable g)
    {u : ℝ} (h : ∀ x, |g x| ≤ u) : Integrable (weighted g f) m := by
  apply (hf.abs.const_mul u).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    change ‖g x * f x‖ ≤ u * |f x|
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

lemma weighted_mass {m : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f m) (hg : Measurable g) {u : ℝ}
    (h : ∀ x, |g x| ≤ u) : mass m (weighted g f) ≤ u * mass m f := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono (weighted_solution hf hg h).abs (hf.abs.const_mul u) ?_
  intro x
  change |g x * f x| ≤ u * |f x|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
