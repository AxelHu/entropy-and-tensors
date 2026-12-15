import SlitRendezvous.Price

/-! Complementary contacts in the distance game without any symmetry assumptions. -/
noncomputable section
open MeasureTheory Set Filter
namespace SlitRendezvous
set_option maxHeartbeats 1100000
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E]


lemma symmetry (p q : Law E) :
    ∫ x, pot p x ∂(q:Measure E) = ∫ x, pot q x ∂(p:Measure E) := by
  have h : Continuous (Function.uncurry (fun x y : E => dist x y)) :=
    continuous_fst.dist continuous_snd
  unfold pot
  rw [integral_integral_swap_of_hasCompactSupport h (HasCompactSupport.of_compactSpace _)]
  exact integral_congr_ae (Eventually.of_forall fun _ => integral_congr_ae
    (Eventually.of_forall fun _ => dist_comm _ _))

lemma mixed_upper {p q : Law E} {r : ℝ}
    (h : ∀ x ∈ (p:Measure E).support, pot q x ≤ r) :
    (∫ x, pot q x ∂(p:Measure E)) ≤ r := by
  have h₀ : pot q ≤ᵐ[(p:Measure E)] fun _ => r := by
    filter_upwards [ae_here p] with x hx
    exact h x hx
  simpa using integral_mono_ae (integ (continuous_pot q) p) (integrable_const _) h₀

lemma mixed_lower {p q : Law E} {r : ℝ}
    (h : ∀ x ∈ (q:Measure E).support, r ≤ pot p x) :
    r ≤ ∫ x, pot p x ∂(q:Measure E) := by
  have h₀ : (fun _ => r) ≤ᵐ[(q:Measure E)] pot p := by
    filter_upwards [ae_here q] with x hx
    exact h x hx
  simpa using integral_mono_ae (integrable_const _) (integ (continuous_pot p) q) h₀

lemma contacts {p q : Law E} {r : ℝ}
    (hp : ∀ x ∈ (q:Measure E).support, r ≤ pot p x)
    (hq : ∀ x ∈ (p:Measure E).support, pot q x ≤ r) :
    (∀ x ∈ (q:Measure E).support, pot p x = r) ∧
    (∀ x ∈ (p:Measure E).support, pot q x = r) := by
  have he : (∫ x, pot p x ∂(q:Measure E)) = r :=
    le_antisymm ((symmetry p q).le.trans (mixed_upper hq)) (mixed_lower hp)
  constructor
  · have hn : 0 ≤ᵐ[(q:Measure E)] (fun x => pot p x - r) := by
      filter_upwards [ae_here q] with x hx
      exact sub_nonneg.mpr (hp x hx)
    have hz : ∫ x, pot p x - r ∂(q:Measure E) = 0 := by
      rw [integral_sub (integ (continuous_pot p) q) (integrable_const _), he]
      simp
    intro x hx
    exact sub_eq_zero.mp (zero_on_support q ((continuous_pot p).sub continuous_const) hn hz x hx)
  · have hn : 0 ≤ᵐ[(p:Measure E)] (fun x => r - pot q x) := by
      filter_upwards [ae_here p] with x hx
      exact sub_nonneg.mpr (hq x hx)
    have hz : ∫ x, r - pot q x ∂(p:Measure E) = 0 := by
      rw [integral_sub (integrable_const _) (integ (continuous_pot q) p), ← symmetry p q, he]
      simp
    intro x hx
    exact (sub_eq_zero.mp (zero_on_support p (continuous_const.sub (continuous_pot q)) hn hz x hx)).symm

lemma equilibrium {p q : Law E} {r s : ℝ}
    (hp : ∀ x, r ≤ pot p x) (hq : ∀ x, pot q x ≤ s)
    (hc : ∀ x ∈ (q:Measure E).support, pot p x = r)
    (hd : ∀ x ∈ (p:Measure E).support, pot q x = s) :
    s = r ∧ price (Set.univ : Set E) = r := by
  have hr := le_antisymm ((mixed_lower (p:=q) (q:=p) (r:=s) fun x hx => (hd x hx).ge).trans
      ((symmetry q p).le.trans (mixed_upper fun x hx => (hc x hx).le)))
    ((mixed_lower (p:=p) (q:=q) fun x _ => hp x).trans
       ((symmetry p q).le.trans (mixed_upper fun x _ => hq x)))
  subst s
  have he : r ∈ caps (Set.univ : Set E) := ⟨q,subset_univ _,fun x _ => hq x⟩
  refine ⟨rfl, le_antisymm (csInf_le ?_ he) (le_csInf ⟨r,he⟩ ?_)⟩
  · obtain ⟨x,_⟩ := (ae_here p).exists
    exact caps_bounded ⟨x,trivial⟩
  · rintro c ⟨v,_,hv⟩
    exact (mixed_lower (p:=p) (q:=v) fun x _ => hp x).trans
      ((symmetry p v).le.trans (mixed_upper fun x _ => hv x trivial))
