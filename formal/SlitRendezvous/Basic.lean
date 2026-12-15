import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Probability measures, topology and the minimizing player on a compact space. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1100000
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E]


abbrev Law (E : Type*) [MeasurableSpace E] := ProbabilityMeasure E

def pot (p : Law E) (x : E) := ∫ y, dist x y ∂(p : Measure E)
def onSet (K : Set E) := {p : Law E | (p : Measure E).support ⊆ K}
def caps (K : Set E) : Set ℝ :=
  {a | ∃ p ∈ onSet K, ∀ x ∈ K, pot p x ≤ a}
def price (K : Set E) := sInf (caps K)

lemma integ {f : E → ℝ} (h : Continuous f) (p : Law E) :
    Integrable f (p : Measure E) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma pot_continuous (x : E) : Continuous (fun p : Law E => pot p x) := by
  let f : C(E,ℝ) := ⟨fun y => dist x y, continuous_const.dist continuous_id⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap f

lemma pot_le (p : Law E) (x y : E) : pot p x ≤ dist x y + pot p y := by
  have hi (v : E) := integ (continuous_const (y:=v) |>.dist (continuous_id (X:=E))) p
  have hr := integral_mono (hi x) ((integrable_const (dist x y)).add (hi y))
    (fun z => dist_triangle x y z)
  simp only [Pi.add_apply] at hr
  rw [integral_add (integrable_const _) (hi y), integral_const] at hr
  simpa [pot] using hr

lemma continuous_pot (p : Law E) : Continuous (pot p) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hl := pot_le p x y
  have hr := pot_le p y x
  rw [dist_comm] at hr
  simp only [Real.dist_eq, abs_le, NNReal.coe_one, one_mul]
  constructor <;> linarith

omit [BorelSpace E] in
lemma ae_here (p : Law E) : ∀ᵐ x ∂(p:Measure E), x ∈ (p : Measure E).support :=
  Measure.support_mem_ae

lemma zero_on_support (p : Law E) {f : E → ℝ} (hf : Continuous f)
    (hn : 0 ≤ᵐ[(p:Measure E)] f)
    (hz : ∫ x, f x ∂(p:Measure E) = 0) :
    ∀ x ∈ (p:Measure E).support, f x = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (integ hf p)).mp hz
  exact fun _ hx => Measure.support_subset_of_isClosed
    (isClosed_eq hf (continuous_const (y:=(0:ℝ)))) he hx
