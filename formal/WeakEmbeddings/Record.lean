import WeakEmbeddings.Conveys

/-! An exact ratio, a small orientation error, and a one-sided implication for terminal membership. -/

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


lemma push_word (m : World E F A) (u v : List Bool) (p q : Sim F) (f : Emb E F) :
    push (word m.φ (u++v)) (p.chain q) f =
      push (word m.φ v) q (push (word m.φ u) p f) := by
  apply emb_ext
  intro y
  rw [ev_push,ev_push,ev_push,word_act_cat,Sim.back_chain]

def Record (l s t j K H c : ℕ) (δ ε : ℝ) (x : F) : Prop :=
  ‖x‖ ≤ c*m.swing K ∧
    ∃ u : List Bool, ∃ q : Sim F,
      u.length = t-s ∧ aligned H u (frag a.2 s (t-s)) ∧
      q.r = (e.flow a l s t).r ∧ Turns q (e.flow a l s t) (c*δ) ∧
      e.Conveys a l t j q ∧
      ∀ y ∈ m.X, dist (delta (push (word m.φ u) q (e.state a l s))
        (e.state a l t) y) x ≤ c*ε

lemma begin_record (h : s+H ≤ t) (l K : ℕ) (δ ε : ℝ) :
    e.Record a l s t s K H 0 δ ε 0 := by
  refine ⟨by simp,_,e.flow a l s t,frag_length a.2 s (t-s),
    aligned.refl (by rw [frag_length];omega),rfl,?_,fun _ _ h => h,?_⟩
  · rw [Nat.cast_zero,zero_mul]
    exact no_turn _
  intro y _
  rw [e.state_next a l (show s ≤ t by omega)]
  simp [delta]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma pad (h : m.Plan l K L R P δ ε) (hc : c ≤ L)
    (hl : l ≤ i) (hi : i+H ≤ s) (hs : s+R ≤ t) (ht : t ≤ T)
    (hg : e.gap a s W l) (hh : s-W ≤ i-l)
    (hz : e.Record a l s t j K d c δ ε x) :
    e.Record a l i t j K H c δ ε x := by
  obtain ⟨hx,u,q,hu,_,hr,hq,hc',he⟩ := hz
  let v := frag a.2 i (s-i)
  refine ⟨hx,v++u,(e.flow a l i s).chain q,?_,?_,?_,?_,?_,?_⟩
  · unfold v
    rw [List.length_append,frag_length,hu]
    omega
  · rw [frag_break a.2 (j:=s) (by omega) (by omega)]
    exact aligned.extend (by unfold v;rw [frag_length];omega) _ _
  · rw [chain_r,hr,← chain_r,e.flow_cat]
  · rw [← e.flow_cat a l i s t]
    simpa only [zero_add] using turns_chain (no_turn (e.flow a l i s)) hq
  · obtain ⟨he',hs'⟩ := h.tiny hc
    have hb := (le_min_iff.mp hs').1
    exact e.conveys_pre a h (by omega) hs ht hr
      (proximity (he m.z m.hz) hx (he'.trans hb) hb) hc'
      (e.protects a hl (by omega) (by omega) hg hh)
      (by rw [dist_self];exact (m.apow _).le)
  intro y hy
  unfold v
  rw [push_word,e.state_next a l (show i ≤ s by omega)]
  exact he y hy

end Book
end World
end WeakEmbeddings
