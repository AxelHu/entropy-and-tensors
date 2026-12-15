import WeakEmbeddings.PeerMotion

/-! Every requested input probe is realized by some row with the old parent. A nearby peer can use the observed entry gate. -/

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


lemma Hits.down (hf : m.Hits f W) (hw : P ≤ W) : m.Hits f P := by
  intro u hu
  let v := List.replicate (W-P) false
  obtain ⟨y,hy,h⟩ := hf (u++v) (by simp [hu,v,Nat.add_sub_of_le hw])
  rw [word_act_cat] at h
  exact ⟨_,m.src.maps_word v hy,h⟩

lemma clearance (m : World E F A) : m.D/m.b + m.width ≤ m.reachRadius := by
  rw [reachRadius,width,← show 7*(m.D/m.b) = m.D/m.b + 6*(m.D/m.b) by ring,
    ← mul_div_assoc,div_le_div_iff₀ m.bp (mul_pos m.bp m.bp)]
  have hh := mul_le_mul_of_nonneg_left m.blt.le (mul_pos m.dp m.bp).le
  nlinarith only [hh,mul_pos m.dp m.bp]

namespace Book
variable (e : m.Book θ T B) (a : Page B T) {b : Page B T}

lemma rows (hr : e.ready a s H W) (u : List Bool) (hu : u.length = W) :
    ∃ b : Page B T, e.Same a b s H ∧ frag b.2 s W = u := by
  subst W
  obtain ⟨ω,hω,h⟩ := Ready.witness hr u.get
  refine ⟨(a.1,ω),(e.same_key a).mpr hω,?_⟩
  change List.ofFn (block ω s u.length) = u
  rw [h,List.ofFn_get]

lemma enters (hH : l ≤ H) (hw : s+W ≤ T)
    (he : e.history l s b = e.history l s a)
    (ha : e.gap a s H l) (hb : e.ready b s H W)
    (hd : dist (e.seed b s) (e.seed a s) ≤ m.width*m.α^s) :
    m.Hits (e.state b l s) W := by
  intro u hu
  obtain ⟨c,hc,hf⟩ := e.rows b hb u hu
  have hq := ((e.equiv_history a).mp he).2
  have hh : e.out c (s-H) = e.out a (s-H) :=
    hc.2.2.trans (e.reads.earlier b a (s-H) (s-l) (by omega) (by omega) hq)
  have hn : e.node c l s = e.node a l s := by
    apply ha.codes c hh
    apply (dist_triangle _ (e.seed c s) _).trans
    have hd' := hd
    rw [← e.same_seed b hc] at hd'
    apply (add_le_add (e.seed_bound c (by omega)) hd').trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right m.clearance (m.apow _).le
  have hk : (e.node b l s).back (e.y c) ∈ m.Y := by
    rw [hq,← hn]
    exact (e.valid c (i:=s-l) (by omega)).2
  refine ⟨e.tail c (s+W),e.tail_in c _,?_⟩
  rw [← e.leaf c hw,pre_plus,hf,hc.1,hc.2.1,word_act_cat] at hk
  rw [state,ev_push]
  exact hk

lemma enters_self (hH : l ≤ H) (hw : s+W ≤ T)
    (ha : e.gap a s H l) (hb : e.ready a s H W) :
    m.Hits (e.state a l s) W :=
  e.enters a hH hw rfl ha hb (by rw [dist_self];exact (mul_pos m.width_pos (m.apow _)).le)

lemma enters_peer (hH : l ≤ H) (hw : t+W ≤ T)
    (hs : s+l ≤ t) (he : e.history l t b = e.history l t a)
    (ha : e.gap a s H l) (hb : e.ready b s H W) :
    m.Hits (e.state b l s) W := by
  apply e.enters a hH (by omega) (e.backward a he (by omega) (by omega)) ha hb
  rw [seed,seed,((e.equiv_history a).mp he).1]
  exact (e.peer_disp a he (by omega) (m.src.maps_word _ m.hz)).trans
    (mul_le_mul_of_nonneg_left (m.pow_antitone (by omega)) m.width_pos.le)

end Book
end World
end WeakEmbeddings
