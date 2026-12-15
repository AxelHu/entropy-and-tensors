import WeakEmbeddings.Joint
import AffineEmbeddings.Transfer

/-! The same modified chain acts almost as the same translation on every peer. -/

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


lemma backward (hb : e.history l t b = e.history l t a) (ht : t ≤ T)
    (hs : s ≤ t) : e.history l s b = e.history l s a := by
  obtain ⟨hw,hq⟩ := (e.equiv_history a).mp hb
  exact (e.equiv_history a).mpr ⟨hw,e.reads.earlier b a (s-l) (t-l)
    (by omega) (by omega) hq⟩

lemma backward_flow (hb : e.history l t b = e.history l t a) (ht : t ≤ T)
    (hs : s ≤ t) : e.flow b l s t = e.flow a l s t := by
  rw [flow,flow,((e.equiv_history a).mp (e.backward a hb ht hs)).2,
    ((e.equiv_history a).mp hb).2]

lemma motion (hb : e.history l t b = e.history l t a) (ht : t ≤ T)
    {y : E} (hy : y ∈ m.X) :
    ‖delta (e.state b l t) (e.state a l t) y‖ ≤ m.width/m.b := by
  obtain ⟨hw,hp⟩ := (e.equiv_history a).mp hb
  rw [norm_delta,state,state,ev_push,ev_push,hw,hp,Sim.dist_back,
    inv_mul_le_iff₀ (e.node a l t).pos]
  apply (e.peer_disp a hb ht (m.src.maps_word _ hy)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (e.node_bounds a l ht).1
    (div_pos m.width_pos m.bp).le)
  exact le_of_eq (by field_simp [m.bp.ne'])

lemma motion_scale (hl : l ≤ s) (hs : s ≤ t) (ht : t ≤ T) (P : ℕ) :
    (e.flow a l s t).r⁻¹ * (m.α^(P+(t-s))/m.b/4) ≤ m.α^P/(4*m.b*m.b) := by
  rw [inv_mul_le_iff₀ (e.flow a l s t).pos]
  apply le_trans _ (mul_le_mul_of_nonneg_right (e.flow_bounds a hl hs ht).1
    (div_pos (m.apow _) (mul_pos (mul_pos (by norm_num) m.bp) m.bp)).le)
  rw [pow_add]
  exact le_of_eq (by field_simp [m.bp.ne'])

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma transfer (h : m.Plan l K L R P δ ε)
    (hb : e.history l t b = e.history l t a)
    (hl : l ≤ s) (hs : s ≤ t) (ht : t+P ≤ T)
    (hr : q.r = (e.flow a l s t).r) (hu : Turns q (e.flow a l s t) (L*δ))
    (u : List Bool) {y : E} (hy : y ∈ m.X) :
    dist (delta (push (word m.φ u) q (e.state b l s)) (e.state b l t) y)
      (delta (push (word m.φ u) q (e.state a l s)) (e.state a l t) y) ≤ ε := by
  have ht' : t ≤ T := by omega
  have ho := e.peer_osc a (e.backward a hb ht' hs) (by omega : s+(P+(t-s)) ≤ T)
  have hm := e.motion a hb ht' hy
  have hm' := e.state_next b l hs
  rw [((e.equiv_history a).mp hb).1,e.backward_flow a hb ht' hs] at hm'
  rw [Model.delta_swap]
  simp only [← hm',← e.state_next a l hs,delta_push] at hm ⊢
  apply (turn_estimate hr hu _ _).trans
  apply le_trans _ h.transfer
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (ho _ (m.src.maps_word u hy) _ (m.src.maps_word _ hy))
      (inv_pos.mpr (e.flow a l s t).pos).le).trans (e.motion_scale a hl hs ht' P))
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (Nat.cast_nonneg L) h.angle.le))

end Book
end World
end WeakEmbeddings
