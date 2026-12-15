import AffineEmbeddings.Alignment

/-! Resolution, population cutoff, angular tolerance and guard length, in this order. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}
variable {d K i a R J M U : ℕ}

def swing (m : Model E F A) (K : ℕ) := m.D * m.α^K / m.b

lemma swing_pos (m : Model E F A) (K : ℕ) : 0 < m.swing K :=
  div_pos (mul_pos m.dp (m.apow _)) m.bp

lemma safe_scales (m : Model E F A) (l : ℕ) :
    ∃ k : ℕ, ∀ K ≥ k, (↑(l*K) : ℝ) * m.swing K ≤ m.g/2 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 m.ap.le m.alt).const_mul
    (l*m.D/m.b)
  rw [mul_zero] at h
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds (half_pos m.gp)))
  refine ⟨k,fun K hK => ?_⟩
  apply le_trans _ (hk K hK).le
  rw [Nat.cast_mul,swing]
  exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

structure Plan (m : Model E F A) (K L R W : ℕ) (δ ε : ℝ) : Prop where
  angle : 0 < δ
  step : m.amplification * m.swing K * (m.α^R*m.D) + (L*δ)*m.swing K ≤ ε
  pool : m.unit W/(4*m.b) + (L*δ)*m.D ≤ ε
  fine : (L:ℝ)*ε + ε ≤ m.unit (4*K)/64
  gap : (L:ℝ)*m.swing K ≤ m.g/2
  eps : 0 < ε
  endgap : 4*K + m.margin ≤ W

lemma plan (m : Model E F A) (K L d : ℕ) (hl : 0 < L) (hg : L*m.swing K ≤ m.g/2) :
    ∃ R ≥ d, ∃ W : ℕ, ∃ δ ε : ℝ, m.Plan K L R W δ ε := by
  let ε := m.unit (4*K)/(64*(L+1))
  have hu := m.unit_pos (4*K)
  have he : 0 < ε := by unfold ε; positivity
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have ht := m.swing_pos K
  have hd := m.dp
  let δ := min (ε/2/(L*m.swing K)) (ε/2/(L*m.D))
  have hδ : 0 < δ := by unfold δ; positivity
  have ho : L*δ*m.swing K ≤ ε/2 :=
    (by have hh := (le_div_iff₀ (mul_pos hl' ht)).mp (min_le_left
          (ε/2/(L*m.swing K)) (ε/2/(L*m.D)))
        unfold δ; linarith only [hh])
  have hp : L*δ*m.D ≤ ε/2 :=
    (by have hh := (le_div_iff₀ (mul_pos hl' hd)).mp (min_le_right
          (ε/2/(L*m.swing K)) (ε/2/(L*m.D)))
        unfold δ; linarith only [hh])
  have hpos := mul_pos (mul_pos m.amp_pos ht) hd
  have hpos' := div_pos (div_pos m.gp (by norm_num : (0:ℝ)<8))
    (mul_pos (by norm_num : (0:ℝ)<4) m.bp)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos he) hpos) m.alt
  obtain ⟨w,hw⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos he) hpos') m.alt
  let R := max r d
  let W := max w (4*K+m.margin)
  have hr' := (le_div_iff₀ hpos).mp ((m.pow_antitone (le_max_left r d)).trans hr.le)
  have hw' := (le_div_iff₀ hpos').mp ((m.pow_antitone (le_max_left w (4*K+m.margin))).trans hw.le)
  refine ⟨R,le_max_right _ _,W,δ,ε,hδ,?_,?_,?_,hg,he,le_max_right _ _⟩
  · unfold R; linarith only [hr',ho]
  · apply (add_le_add _ hp).trans (le_of_eq (add_halves _))
    apply le_trans _ hw'
    unfold W unit
    exact le_of_eq (by ring)
  · unfold ε; field_simp
    exact le_of_eq (by ring)

end Model
end AffineEmbeddings
