import WeakEmbeddings.Impulse
import WeakEmbeddings.Canvas

/-! Transfer only local membership, not a canonical address, through a modified prefix. The output test is independent of the chosen peer. -/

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

open AffineEmbeddings.Model (Turns unwind no_turn aligned turn_estimate norm_delta
  norm_unwind delta_triangle)
variable {u v : List Bool} {x : F} {q p : Sim F} {f g : Emb E F}


namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {b : Page B T} {J U V : ℕ}


def Conveys (l t j : ℕ) (q : Sim F) : Prop :=
  ∀ y, dist y (e.pin l t a) ≤ m.room → q.act y ∈ m.Y → (e.flow a l j t).act y ∈ m.Y

lemma proximity (h : dist (delta f g m.z) x ≤ c*ε)
    (hx : ‖x‖ ≤ c*m.swing K) (he : c*ε ≤ 1) (hs : c*m.swing K ≤ 1) :
    dist (m.Anchor f) (m.Anchor g) ≤ 2 := by
  rw [Anchor,Anchor,← norm_delta]
  have ht := norm_le_norm_add_norm_sub x (delta f g m.z)
  rw [← dist_eq_norm,dist_comm] at ht
  linarith only [ht,h,hx,he,hs]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma at_buffer (h : m.Plan l K L R P δ ε) (hl : l ≤ s)
    (hs : s+R ≤ t) (ht : t ≤ T) (hr : q.r = (e.flow a l s t).r)
    (he : dist (m.Anchor (push (word m.φ u) q (e.state a l s))) (e.pin l t a) ≤ 2)
    {y : F} (hy : dist y (e.pin l t a) ≤ m.room) :
    dist (q.act y) (m.Anchor (e.state a l s)) ≤ m.margin l + m.margin l / 2 := by
  let y' := m.Anchor (push (word m.φ u) q (e.state a l s))
  have hq : dist y y' ≤ 2*m.room :=
    (dist_triangle_right _ _ (e.pin l t a)).trans (by
      change dist y _ + dist (m.Anchor _) _ ≤ _
      linarith only [hy,he,m.room_ge])
  have hh : q.r ≤ m.α^R/m.b := by
    rw [hr]
    exact (e.flow_bounds a hl (show s ≤ t by omega) ht).2.trans
      (div_le_div_of_nonneg_right (m.pow_antitone (by omega)) m.bp.le)
  have h₁ : dist (q.act y) (q.act y') ≤ m.margin l := by
    rw [Sim.dist_act]
    exact (mul_le_mul hh hq dist_nonneg (q.pos.le.trans hh)).trans h.buffer
  apply (dist_triangle _ (q.act y') _).trans
  refine add_le_add h₁ ?_
  unfold y' Anchor
  rw [ev_push,Sim.act_back]
  exact normalized_dist (e.state_bounds a l s) e.band.small
    (e.state_band a hl (by omega)) (m.src.maps_word _ m.hz) m.hz

lemma conveys_pre (h : m.Plan l K L R P δ ε) (hl : l ≤ s)
    (hs : s+R ≤ t) (ht : t ≤ T) (hr : q.r = (e.flow a l s t).r)
    (he : dist (m.Anchor (push (word m.φ u) q (e.state a l s))) (e.pin l t a) ≤ 2)
    (hq : e.Conveys a l t j q) (hp : m.Protects l p f)
    (hf : dist (m.Anchor f) (m.Anchor (e.state a l s)) ≤ m.α^(t-s+K)) :
    e.Conveys a l t j (p.chain q) := by
  intro y hy ha
  rw [Sim.act_chain] at ha
  apply hq y hy
  have hn : m.α^(t-s+K) ≤ m.margin l := by
    apply le_trans _ h.buffer
    apply (m.pow_antitone (by omega : R ≤ t-s+K)).trans
    apply (le_div_iff₀ m.bp |>.mpr (mul_le_of_le_one_right (m.apow R).le m.blt.le)).trans
    exact le_mul_of_one_le_right (div_pos (m.apow _) m.bp).le (by linarith only [m.room_ge])
  have hd := e.at_buffer a h hl hs ht hr he hy
  have hg := hp _ ha
  rw [Sim.back_act] at hg
  apply hg
  apply (dist_triangle_right _ _ (m.Anchor (e.state a l s))).trans
  linarith only [hd,hf,hn,m.margin_pos l]

end Book
end World
end WeakEmbeddings
