import WeakEmbeddings.Probe

/-! Convert an ambient membership test into a uniform radius at the normalized target. -/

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


def Protects (m : World E F A) (l : ℕ) (p : Sim F) (f : Emb E F) :=
  ∀ y : F, y ∈ m.Y → dist (p.back y) (m.Anchor f) ≤ 8*m.margin l → p.back y ∈ m.Y

namespace Book
variable (e : m.Book θ T B) (a : Page B T)

lemma state_anchor (l i : ℕ) :
    m.Anchor (e.state a l i) = (e.node a l i).back (e.seed a i) := by
  rw [Anchor,state,ev_push];rfl

lemma protects (hl : l ≤ i) (hij : i ≤ j) (hj : j ≤ T)
    (hg : e.gap a j H l) (hh : j-H ≤ i-l) :
    m.Protects l (e.flow a l i j) (e.state a l j) := by
  have h : Guards m.Y e.y e.out (i-l) (j-l) (e.node a l i)
      (e.node a l j) (e.seed a j) (m.reachRadius*m.α^j) :=
    hg.later e.reads m.dst hh (by omega : i-l ≤ T)
  intro y hy hd
  have he : (e.flow a l i j).back y = (e.node a l j).back ((e.node a l i).act y) := by
    simpa only [flow,Sim.back_act] using
      part_back (e.node a l i) (e.node a l j) ((e.node a l i).act y)
  rw [he,e.state_anchor,Sim.dist_back,← div_eq_inv_mul,div_le_iff₀ (e.node a l j).pos] at hd
  rw [he]
  apply h.keeps
  · rwa [Sim.back_act]
  rw [mul_comm] at hd
  exact hd.trans (e.gap_width a (hl.trans hij) hj)

lemma day_pre (i n : ℕ) (x : E) :
    ev (e.state a l i) ((word m.φ (List.ofFn (block a.2 i n))).act x) =
      (e.node a l i).back
        (ev (e.map a.1) ((word m.φ (pre (i+n) a.2)).act x)) := by
  rw [state,ev_push,pre_plus,word_act_cat];rfl

lemma start_end (i n l : ℕ) :
    push (word m.φ (List.ofFn (block a.2 i n))) (e.flow a l i (i+n)) (e.state a l i) =
      e.state a l (i+n) := by
  simpa only [Nat.add_sub_cancel_left] using e.state_next a l (Nat.le_add_right i n)

lemma flow_width (hl : l ≤ i) (hi : i+n ≤ T) :
    (e.node a l i).r * (m.margin l*m.b*m.α^n) ≤ 2 * (m.D/m.b*m.α^(i+n)) := by
  have hp := mul_pos (mul_pos (m.margin_pos l) m.bp) (m.apow n)
  apply (mul_le_mul_of_nonneg_right (e.node_bounds a l (i:=i) (by omega)).2 hp.le).trans
  have he : m.α^i = m.α^(i-l)*m.α^l := by rw [← pow_add,Nat.sub_add_cancel hl]
  rw [margin,pow_add,he]
  exact le_of_eq (by field_simp [m.bp.ne'])

end Book
end World
end WeakEmbeddings
