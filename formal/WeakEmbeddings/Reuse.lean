import WeakEmbeddings.Lift

/-! A certificate from one page may be applied to any of its retained peers. -/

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


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma reuse (h : m.Plan l K L R P δ ε) (hc : c ≤ L) (hg : m.margin l ≤ 1)
    (hb : b ∈ e.peers a l H W V t) (ht : t+W ≤ T)
    (hl : l ≤ s) (hs : s ≤ j) (hj : j ≤ t) (hh : t-H ≤ j-l)
    (hw : t-s+P ≤ W) (hi : m.Hits (e.state b l s) W)
    (hz : e.Record a l s t j K d c δ ε x) :
    ∃ f : Emb E F, m.Bounds (e.strength a l t) f ∧
      m.TestsIn f (e.exitSet a l H W V t j) P ∧
      ∀ y ∈ m.X, dist (delta f (e.state b l t) y) x ≤ m.α^(4*K)/128 := by
  obtain ⟨hx,u,q,hu,_,hr,hq,hc',he⟩ := hz
  have heq := (e.relates a hb).1
  have ht' : t ≤ T := by omega
  let f := push (word m.φ u) q (e.state b l s)
  have hz' (y : E) (hy : y ∈ m.X) :
      dist (delta f (e.state b l t) y) x ≤ c*ε+ε := by
    have htr := hq.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h.angle.le)
    have hh' := e.transfer a h heq hl (hs.trans hj) (by omega) hr htr u hy
    apply (dist_triangle _ (delta (push (word m.φ u) q (e.state a l s)) (e.state a l t) y) _).trans
    rw [add_comm ((c:ℝ)*ε) ε]
    exact add_le_add hh' (he y hy)
  refine ⟨f,e.switch_scale a heq ht' (hs.trans hj) hu hr,?_,
    fun y hy => (hz' y hy).trans (h.error hc)⟩
  apply hi.lift (by omega)
  intro y hy ha
  have hd : dist (ev f y) (ev (e.state b l t) y) ≤ c*m.swing K + (c*ε+ε) := by
    rw [← norm_delta]
    have hh' := norm_le_norm_add_norm_sub x (delta f (e.state b l t) y)
    rw [← dist_eq_norm,dist_comm] at hh'
    exact hh'.trans (add_le_add hx (hz' y hy))
  apply e.discharge a hb (hl.trans hs) hj ht' hh hc' _ _ ha
  · apply (dist_triangle _ (ev (e.state b l t) y) _).trans
    apply (add_le_add hd (normalized_dist (e.state_bounds b l t) e.band.small
      (e.state_band b (hl.trans (hs.trans hj)) ht') hy m.hz)).trans
    linarith only [h.safe hc,m.margin_pos l]
  · have hm := e.motion a heq ht' hy
    rw [norm_delta] at hm
    have hx' := (le_min_iff.mp (h.tiny hc).2).1
    have hx'' := (h.error hc).trans
      (div_le_div_of_nonneg_right (m.ale _) (by norm_num : (0:ℝ) ≤ 128))
    have hs' := normalized_dist (e.state_bounds a l t) e.band.small
      (e.state_band a (hl.trans (hs.trans hj)) ht') hy m.hz
    apply (dist_triangle _ (ev (e.state b l t) y) _).trans
    apply (add_le_add hd (dist_triangle _ (ev (e.state a l t) y) _)).trans
    apply (add_le_add le_rfl (add_le_add hm hs')).trans
    unfold room
    linarith only [hx',hx'',hg]

end Book
end World
end WeakEmbeddings
