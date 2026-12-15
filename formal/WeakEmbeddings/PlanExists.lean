import WeakEmbeddings.Plan

/-! The lag width and the observation depth may be chosen as large as necessary. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}

variable {K L R P c t s j' : ℕ} {δ ε : ℝ}


lemma shrink (m : World E F A) {ε : ℝ} (he : 0 < ε) (a : ℝ) :
    ∃ n : ℕ, ∀ j ≥ n, m.α^j*a ≤ ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one m.ap.le m.alt).mul_const a
  rw [zero_mul] at h
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  exact ⟨k,fun j hj => (hk j hj).le⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma plan (hl : 0 < L) (hg : L*m.swing K ≤ min 1 (m.margin l/8)) (d S : ℕ) :
    ∃ R ≥ d, ∃ P ≥ S, ∃ δ ε : ℝ, m.Plan l K L R P δ ε := by
  let ε := min (m.swing K) (m.α^(4*K)/128/(L+1))
  have he : 0 < ε := lt_min (m.swing_pos _) (div_pos
    (div_pos (m.apow _) (by norm_num)) (by positivity))
  have hf : L*ε + ε ≤ m.α^(4*K)/128 := by
    rw [← add_one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (L:ℝ)+1)).mp (min_le_right _ _)
  have hL : 0 < (L:ℝ) := by exact_mod_cast hl
  have hp := m.swing_pos K
  have hq := div_pos m.width_pos m.bp
  let δ := min (ε/2/(L*m.swing K)) (ε/2/(L*(m.width/m.b)))
  have hδ : 0 < δ := lt_min (div_pos (half_pos he) (mul_pos hL hp))
    (div_pos (half_pos he) (mul_pos hL hq))
  have h₁ : L*δ*m.swing K ≤ ε/2 := by
    rw [mul_comm (L:ℝ),mul_assoc]
    exact (le_div_iff₀ (mul_pos hL hp)).mp (min_le_left _ _)
  have h₂ : L*δ*(m.width/m.b) ≤ ε/2 := by
    rw [mul_comm (L:ℝ),mul_assoc]
    exact (le_div_iff₀ (mul_pos hL hq)).mp (min_le_right _ _)
  obtain ⟨r,hr⟩ := m.shrink (half_pos he) (m.amplification*m.swing K*m.D)
  obtain ⟨r',hr'⟩ := m.shrink (m.margin_pos l) (2*m.room/m.b)
  obtain ⟨p,hp'⟩ := m.shrink (half_pos he) (1/(4*m.b*m.b))
  obtain ⟨p',hp''⟩ := m.shrink (div_pos (m.apow (4*K))
    (by norm_num : (0:ℝ) < 128)) (m.D/m.b)
  let R := d+r+r'
  let P := S+p+p'
  refine ⟨R,by unfold R; omega,P,by unfold P; omega,δ,ε,hl,hδ,he,
    min_le_left _ _,?_,?_,hf,hg,?_,?_⟩
  · linarith only [h₁,hr R (by unfold R; omega)]
  · have h := hp' P (by unfold P; omega)
    rw [← mul_div_assoc,mul_one] at h
    linarith only [h,h₂]
  · apply le_trans _ (hr' R (by unfold R; omega))
    exact le_of_eq (by ring)
  rw [mul_comm]
  exact hp'' P (by unfold P; omega)

end World
end WeakEmbeddings
