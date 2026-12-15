import SlitRendezvous.Contract
import SlitRendezvous.Game

/-! The abstract slit principle. The kernel equations only have to hold when an actual competitor achieves complementary contact. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1100000
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E]


def Shift (v q : Law E) (pole : Fin 6 → E) (i : Fin 6) :=
  touched v (pole i) - touched q (pole i)

/-- The unproved analytic input from applying the resolvent equation
to a competitor. No assumption of symmetry of v or of the slit. -/
def Respond (K : Set E) (p q : Law E) (pole : Fin 6 → E)
    (r L b c : ℝ) : Prop :=
  ∀ v : Law E, Challenge p v r K →
  ∃ (Ω Y : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Y)
    (m : Measure Ω) (n : Measure Y), IsFiniteMeasure m ∧ IsFiniteMeasure n ∧
    Nonempty (Recovery m n L b c (Shift v q pole))

variable {K : Set E} {p q : Law E} {pole : Fin 6 → E} {r s L b c : ℝ}

omit [BorelSpace E] [CompactSpace E] in
theorem force_six (h : Respond K p q pole r L b c) (hs : Scale L b c)
    {v : Law E} (hv : Challenge p v r K) :
    ∀ i, touched v (pole i) = touched q (pole i) := by
  obtain ⟨Ω,Y,hm,hn,m,n,tm,tn,⟨z⟩⟩ := h v hv
  intro i
  exact sub_eq_zero.mp ((z.zero hs).1 i)

theorem slit (h : Respond K p q pole r L b c) (hs : Scale L b c)
    (hK : IsClosed K) (hp : p ∈ onSet K) (hdual : Saddle p q r s)
    (hm : ∃ i, pole i ∉ K ∧ 0 < touched q (pole i)) :
    price (Set.univ : Set E) = r ∧ s = r ∧ price (Set.univ : Set E) < price K := by
  obtain ⟨i,hout,hq⟩ := hm
  exact strict_slit hK hp hdual hout hq (fun _ hv => force_six h hs hv i)
