import CriticalSlices.Rigid
import CriticalSlices.Inflate

/-! All high-rate approximants have small projected entropy. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {D : SIFS A E} {d : ℝ} {V : Space E}

lemma Flat.cutoff (h : Flat D d V) (hv : D.Stable V) (hd : 0 ≤ d)
    (hs : d*D.chi < D.μ.H id) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ {B : Type u} [Fintype B] (p : Block A B) (hp : p.RealCode),
      (d-u)*p.dur D < p.credit → d-u < (p.sys D hp).dim →
      p.read D V - D.toll ≤ (d+ε-finrank ℝ V)*p.dur D := by
  let t := min 1 (ε/3)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have htε : t ≤ ε/3 := min_le_right _ _
  -- Make the price control match the base threshold.
  obtain ⟨ξ,hξ,hx⟩ := h t ht
  let t' := min ξ t
  have ht₁ : 0 < t' := by unfold t'; positivity
  let c := t' / (2*(d+1))
  have hc : 0 < c := by unfold c; positivity
  have hct : c*(d+1) = t'/2 := by unfold c;field_simp
  let b := c / D.chi
  have hb : 0 < b := div_pos hc D.chi_pos
  have eb : b*D.chi = c := div_mul_cancel₀ _ D.chi_pos.ne'
  let u := min (t'/2) (b*(D.μ.H id-d*D.chi))
  have hu : 0 < u := lt_min (by positivity) (mul_pos hb (by linarith))
  refine ⟨u,hu,?_⟩
  intro B ft p hp hg hz
  let a := (p.dur D)⁻¹
  have hm : 0 < p.dur D := (p.sys D hp).chi_pos
  have ha : 0 < a := inv_pos.mpr hm
  have ea : a*p.dur D = 1 := inv_mul_cancel₀ hm.ne'
  suffices hh' : a*(p.read D V-D.toll) ≤ d+ε-finrank ℝ V by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    rwa [mul_left_comm a (d+ε-finrank ℝ V),ea,mul_one]
  let z := d-t'
  have mg : d * (a*p.dur D+b*(raw D).dur D) < a*p.credit+b*(raw D).credit := by
    rw [raw_time,raw_gain,ea]
    have eg := mul_lt_mul_of_pos_left hg ha
    rw [mul_left_comm,ea,mul_one] at eg
    have e : u ≤ b*(D.μ.H id-d*D.chi) := min_le_right _ _
    linarith only [e,eg]
  have mz : z * (a*p.dur D+b*(raw D).dur D) <
      a*(p.sys D hp).s+b*((raw D).sys D (raw_code D)).s := by
    rw [ea,raw_time,eb]
    rw [SIFS.dim,lt_div_iff₀ (p.sys D hp).chi_pos] at hz
    have ez := mul_lt_mul_of_pos_left hz ha
    change a*((d-u)*p.dur D) < _ at ez
    rw [mul_left_comm,ea,mul_one] at ez
    have e : u ≤ t'/2 := min_le_left _ _
    unfold z
    linarith only [ez,e,hct,hc,mul_nonneg ht₁.le hc.le,
      mul_nonneg hb.le ((raw D).sys D (raw_code D)).s_nn]
  have hl : ∀ l : Plan D d, z < l.sys.dim → l.sys.costV V ≤ d+t := by
    intro l hq
    unfold z at hq
    have hxi : t' ≤ ξ := min_le_left _ _
    exact hx l (by linarith)
  have hu' := p.inflate D (raw D) V hp (raw_code D) ha hb hv mg mz hl
  rw [ea,raw_time,eb] at hu'
  refine hu'.trans ?_
  have h₂ : t' ≤ t := min_le_right _ _
  linarith only [hct,htε,h₂,ht,mul_le_mul_of_nonneg_right ht' hc.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ V)) hc.le]

end FixedSlices
