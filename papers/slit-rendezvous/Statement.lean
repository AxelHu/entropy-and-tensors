import SlitRendezvous

/-! The checked implication. Two explicit analytic inputs remain:
the pair of back-substitution identities with their densities and moments
(ArcPair), and the signed column equations for a tied competitor (Respond).
The paper proves existence and applicability on the Reuleaux boundary. -/

noncomputable section
open Set MeasureTheory SlitRendezvous
namespace CheckSlitRendezvous

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E]

def value (K : Set E) : ℝ :=
  sInf {t | ∃ v : ProbabilityMeasure E, (v : Measure E).support ⊆ K ∧
    ∀ x ∈ K, (∫ y, dist x y ∂(v:Measure E)) ≤ t}

theorem removing_one_atom {K : Set E} {poles : Fin 6 → E}
    {p q : ProbabilityMeasure E} {r s L b c : ℝ}
    (a : ArcPair p q r s b c)
    (hb : b ∈ Icc (1/10^10 : ℝ) (5/10^9))
    (hc : c ∈ Icc (8168/10^7 : ℝ) (8171/10^7))
    (hl : L ∈ Icc (0:ℝ) (11/10))
    (h : Respond K p q poles r L b c)
    (hK : IsClosed K)
    (ha : ∀ x, a.t x = 0 ∨ c ≤ a.t x → x ∈ K)
    (hq : ∀ i, 0 < (q:Measure E).real {poles i})
    (hm : ∃ i, poles i ∉ K) :
    value (Set.univ : Set E) = r ∧ s = r ∧ value (Set.univ : Set E) < value K :=
  arc_slit a hb hc hl h hK ha hq hm

end CheckSlitRendezvous

#print axioms CheckSlitRendezvous.removing_one_atom
