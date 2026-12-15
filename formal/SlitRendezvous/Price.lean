import SlitRendezvous.Basic

/-! Attainment of the weakly compact minimization, including arbitrary closed slits. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1100000
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E]


variable {K : Set E}

lemma closed_laws (hK : IsClosed K) (hne : K.Nonempty) : IsClosed (onSet K) := by
  let f : C(E,ℝ) := ⟨_, Metric.continuous_infDist_pt K⟩
  have eq : onSet K = {p : Law E | ∫ x, f x ∂(p:Measure E) = 0} := by
    ext p
    constructor
    · intro hp
      change ∫ x, f x ∂(p:Measure E) = 0
      have he : f =ᵐ[(p:Measure E)] fun _ => (0:ℝ) := by
        filter_upwards [ae_here p] with x hx
        exact Metric.infDist_zero_of_mem (hp hx)
      rw [integral_congr_ae he, integral_zero]
    · intro hp x hx
      have hn : 0 ≤ᵐ[(p:Measure E)] (fun x => f x) :=
        Eventually.of_forall fun _ => Metric.infDist_nonneg
      have he := zero_on_support p f.continuous hn hp x hx
      rw [← hK.closure_eq]
      exact (Metric.mem_closure_iff_infDist_zero hne).mpr he
  rw [eq]
  exact isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap f) continuous_const

lemma closed_caps (hK : IsClosed K) (hne : K.Nonempty) : IsClosed (caps K) := by
  let T : Set (Law E × ℝ) :=
    Prod.fst ⁻¹' onSet K ∩ ⋂ x ∈ K, {z | pot z.1 x ≤ z.2}
  have ht : IsClosed T := ((closed_laws hK hne).preimage continuous_fst).inter
    (isClosed_biInter fun x _ => isClosed_le ((pot_continuous x).comp continuous_fst)
      continuous_snd)
  have eq : caps K = Prod.snd '' T := by
    ext a
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨(p,a), ⟨hp,mem_iInter₂.mpr h⟩, rfl⟩
    · rintro ⟨⟨p,r⟩,⟨hp,h⟩,rfl⟩
      have h₁ := mem_iInter₂.mp h
      exact ⟨p,hp,fun x hx => h₁ x hx⟩
  rw [eq]
  exact isClosedMap_snd_of_compactSpace _ ht

omit [BorelSpace E] [CompactSpace E] in
lemma caps_bounded (hn : K.Nonempty) : BddBelow (caps K) := by
  obtain ⟨x,hx⟩ := hn
  refine ⟨0, ?_⟩
  rintro z ⟨p,_,hp⟩
  exact (integral_nonneg (fun _ => dist_nonneg)).trans (hp x hx)

lemma attained (hK : IsClosed K) (hne : K.Nonempty) {p : Law E} (hp : p ∈ onSet K) :
    ∃ q ∈ onSet K, ∀ x ∈ K, pot q x ≤ price K := by
  obtain ⟨y,_,hy⟩ := hK.isCompact.exists_isMaxOn hne (continuous_pot p).continuousOn
  have hc : (caps K).Nonempty := ⟨pot p y,p,hp,fun _ hx => hy hx⟩
  exact (closed_caps hK hne).csInf_mem hc (caps_bounded hne)
