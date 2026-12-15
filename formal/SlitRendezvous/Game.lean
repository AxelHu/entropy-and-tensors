import SlitRendezvous.Contact

/-! A strict increase for an arbitrary closed subset missing a forced minimizer atom. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1100000
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E]


def touched (p : Law E) (x : E) := (p:Measure E).real {x}

omit [BorelSpace E] in
lemma touched_zero {K : Set E} {p : Law E} (h : p ∈ onSet K) {x : E} (hx : x ∉ K) :
    touched p x = 0 := by
  have h₀ : (p:Measure E) {x} = 0 := by
    apply measure_mono_null (t:=((p:Measure E).support)ᶜ) _ Measure.measure_compl_support
    exact singleton_subset_iff.mpr (fun hx' => hx (h hx'))
  simp [touched,Measure.real,h₀]

structure Saddle (p q : Law E) (r s : ℝ) : Prop where
  low : ∀ x, r ≤ pot p x
  high : ∀ x, pot q x ≤ s
  onMin : ∀ x ∈ (q:Measure E).support, pot p x = r
  onMax : ∀ x ∈ (p:Measure E).support, pot q x = s

structure Challenge (p v : Law E) (r : ℝ) (K : Set E) : Prop where
  carried : v ∈ onSet K
  ceiling : ∀ x ∈ K, pot v x ≤ r
  primary : ∀ x ∈ (v:Measure E).support, pot p x = r
  secondary : ∀ x ∈ (p:Measure E).support, pot v x = r

lemma equality_or_challenge {K : Set E} {p : Law E} {r : ℝ}
    (hc : IsClosed K) (hp : p ∈ onSet K) (h : ∀ x, r ≤ pot p x)
    (hprice : price K ≤ r) : ∃ v, Challenge p v r K := by
  obtain ⟨x,hx⟩ := (ae_here p).exists
  obtain ⟨v,hv,hh⟩ := attained hc ⟨x,hp hx⟩ hp
  have ha : ∀ x ∈ K, pot v x ≤ r := fun x hx => (hh x hx).trans hprice
  obtain ⟨h₁,h₂⟩ := contacts (p:=p) (q:=v) (r:=r) (fun x _ => h x)
    (fun x hx => ha x (hp hx))
  exact ⟨v,hv,ha,h₁,h₂⟩

theorem strict_slit {K : Set E} {p q : Law E} {r s : ℝ}
    (hc : IsClosed K) (hp : p ∈ onSet K) (h : Saddle p q r s)
    {x : E} (hx : x ∉ K) (hq : 0 < touched q x)
    (force : ∀ v, Challenge p v r K → touched v x = touched q x) :
    price (Set.univ : Set E) = r ∧ s = r ∧ price (Set.univ : Set E) < price K := by
  obtain ⟨e₁,e₂⟩ := equilibrium h.low h.high h.onMin h.onMax
  refine ⟨e₂,e₁,?_⟩
  rw [e₂]
  by_contra! hn
  obtain ⟨v,hv⟩ := equality_or_challenge hc hp h.low hn
  have he := force v hv
  rw [touched_zero hv.carried hx] at he
  exact hq.ne he
