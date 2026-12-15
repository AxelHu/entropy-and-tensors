import WeakEmbeddings.Signals
import WeakEmbeddings.Peers
import AffineEmbeddings.Record

/-! Parameters chosen before the experiment. The angular and additive tolerances can depend on the population cutoff. -/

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


def swing (m : World E F A) (K : ℕ) := m.α^K/m.b

lemma swing_pos (m : World E F A) (K : ℕ) : 0 < m.swing K :=
  div_pos (m.apow _) m.bp

def room (m : World E F A) := 10 + m.width/m.b

lemma room_ge (m : World E F A) : 10 ≤ m.room :=
  le_add_of_nonneg_right (div_pos m.width_pos m.bp).le

lemma room_pos (m : World E F A) : 0 < m.room :=
  lt_of_lt_of_le (by norm_num) m.room_ge

lemma swings (m : World E F A) (l u : ℕ) :
    ∃ k : ℕ, ∀ K ≥ k, ((u*K:ℕ):ℝ)*m.swing K ≤ min 1 (m.margin l/8) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 m.ap.le m.alt).const_mul
    ((u:ℝ)/m.b)
  rw [mul_zero] at h
  have hp := lt_min zero_lt_one (div_pos (m.margin_pos l) (by norm_num : (0:ℝ) < 8))
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hp))
  refine ⟨k,fun K hK => le_trans ?_ (hk K hK).le⟩
  rw [Nat.cast_mul,swing]
  exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

structure Plan (m : World E F A) (l K L R P : ℕ) (δ ε : ℝ) : Prop where
  large : 0 < L
  angle : 0 < δ
  eps : 0 < ε
  eps_le : ε ≤ m.swing K
  step : m.amplification * m.swing K * (m.α^R*m.D) + (L*δ)*m.swing K ≤ ε
  transfer : m.α^P/(4*m.b*m.b) + (L*δ)*(m.width/m.b) ≤ ε
  fine : (L:ℝ)*ε + ε ≤ m.α^(4*K)/128
  gap : L*m.swing K ≤ min 1 (m.margin l/8)
  buffer : m.α^R/m.b * (2*m.room) ≤ m.margin l
  tail : m.D/m.b*m.α^P ≤ m.α^(4*K)/128

lemma Plan.tiny (h : m.Plan l K L R P δ ε) (hc : c ≤ L) :
    (c:ℝ)*ε ≤ c*m.swing K ∧ (c:ℝ)*m.swing K ≤ min 1 (m.margin l/8) :=
  ⟨mul_le_mul_of_nonneg_left h.eps_le (by positivity),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (m.swing_pos _).le).trans h.gap⟩

lemma Plan.error (h : m.Plan l K L R P δ ε) (hc : c ≤ L) :
    (c:ℝ)*ε+ε ≤ m.α^(4*K)/128 :=
  (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h.eps.le) le_rfl).trans h.fine

lemma Plan.safe (h : m.Plan l K L R P δ ε) (hc : c ≤ L) :
    (c:ℝ)*m.swing K + (c:ℝ)*ε + ε ≤ m.margin l := by
  obtain ⟨h₁,h₂⟩ := h.tiny hc
  have ha := h.tiny (show 1 ≤ L from h.large)
  rw [Nat.cast_one,one_mul,one_mul] at ha
  linarith only [h₁,(le_min_iff.mp h₂).2,ha.1,(le_min_iff.mp ha.2).2,m.margin_pos l]

end World
end WeakEmbeddings
