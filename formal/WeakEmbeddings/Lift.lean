import WeakEmbeddings.Entry

/-! The canonical address need not survive any change; local membership alone suffices. -/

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


def TestsIn (m : World E F A) (f : Emb E F) (Y : Set F) (P : ℕ) :=
  ∀ v : List Bool, v.length = P → ∃ y ∈ m.X, ev f ((word m.φ v).act y) ∈ Y

lemma Hits.lift {u : List Bool} {Y : Set F} {p : Sim F}
    (h : m.Hits f W) (hw : u.length+P ≤ W)
    (ha : ∀ y ∈ m.X, p.act (ev (push (word m.φ u) p f) y) ∈ m.Y →
      ev (push (word m.φ u) p f) y ∈ Y) :
    m.TestsIn (push (word m.φ u) p f) Y P := by
  intro v hv
  obtain ⟨y,hy,hh⟩ := h.down hw (u++v) (by simp [hv])
  refine ⟨y,hy,ha _ (m.src.maps_word v hy) ?_⟩
  rw [ev_push,Sim.act_back]
  rwa [word_act_cat] at hh

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {b : Page B T} {J U V : ℕ}

def exitSet (l H W V t j : ℕ) :=
  if e.Clear a l H W V t then m.Y else (e.flow a l j t).act ⁻¹' m.Y

lemma switch_scale (he : e.history l t b = e.history l t a) (ht : t ≤ T)
    (hs : s ≤ t) (hu : u.length = t-s) (hr : q.r = (e.flow a l s t).r) :
    m.Bounds (e.strength a l t) (push (word m.φ u) q (e.state b l s)) := by
  have hx := (e.state_bounds b l s).through u q
  have hh : e.strength b l t = e.strength a l t := by
    rw [strength,strength,((e.equiv_history a).mp he).2]
  have hh' := e.strength_next b l hs
  rw [e.backward_flow a he ht hs,hh] at hh'
  rw [hu] at hx
  have hq : m.scaleAt (e.strength b l s) (t-s) q = e.strength a l t := by
    rw [← hh',scaleAt,scaleAt,hr]
  rwa [hq] at hx

lemma discharge (hb : b ∈ e.peers a l H W V t)
    (hl : l ≤ j) (hj : j ≤ t) (ht : t ≤ T) (hh : t-H ≤ j-l)
    (hq : e.Conveys a l t j q) {y : F}
    (hy : dist y (e.pin l t b) ≤ 2*m.margin l)
    (hd : dist y (e.pin l t a) ≤ m.room) (hs : q.act y ∈ m.Y) :
    y ∈ e.exitSet a l H W V t j := by
  have hz := hq y hd hs
  rw [exitSet]
  split
  · rename_i ha
    obtain ⟨he,hc,_⟩ := e.relates a hb
    have hg := e.protects b hl hj ht (hc.mpr ha).2.1 hh
    rw [e.backward_flow a he ht hj] at hg
    have hh' := hg _ hz
    rw [Sim.back_act] at hh'
    exact hh' (hy.trans (by linarith only [m.margin_pos l]))
  exact hz

end Book
end World
end WeakEmbeddings
