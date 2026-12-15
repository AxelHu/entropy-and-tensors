import WeakEmbeddings.Book

/-! Lagged scalar, map and target increments at all valid cuts. -/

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

namespace Book
variable (e : m.Book θ T B) (a : Page B T)

def node (l i : ℕ) := e.out a (i-l)

def strength (l i : ℕ) := m.scaleAt e.scale i (e.node a l i)

def state (l i : ℕ) := push (word m.φ (pre i a.2)) (e.node a l i) (e.map a.1)

def flow (l i j : ℕ) := part (e.node a l i) (e.node a l j)

lemma state_tail (l : ℕ) (hi : i ≤ T) : ev (e.state a l i) (e.tail a i) ∈ m.Y := by
  rw [state,ev_push,e.leaf a hi,node]
  exact (e.valid a (by omega)).2

lemma state_bounds (l i : ℕ) : m.Bounds (e.strength a l i) (e.state a l i) := by
  simpa only [pre_length] using (e.bounds a.1).through (pre i a.2) (e.node a l i)

lemma node_cut (l : ℕ) (hi : i ≤ T) :
    Node m.ψ (m.level θ e.scale (i-l)) (e.node a l i) :=
  (e.valid a (by omega)).1

lemma node_bounds (l : ℕ) (hi : i ≤ T) :
    m.b*m.α^(i-l) ≤ (e.node a l i).r ∧ (e.node a l i).r ≤ m.α^(i-l)/m.b :=
  e.band.node_bounds (e.node_cut a l hi)

lemma state_band (hl : l ≤ i) (hi : i ≤ T) :
    Band (θ*m.α^l) (e.strength a l i) m.b := by
  have hb := (e.band.next (e.node_cut a l hi)).delay l
  rw [strength,scaleAt,← Nat.sub_add_cancel hl,pow_add,
    Nat.add_sub_cancel,← div_mul_eq_mul_div,mul_assoc] at *
  exact hb

lemma flow_cut (hl : l ≤ i) (hij : i ≤ j) (hj : j ≤ T) :
    Node m.ψ (m.level (θ*m.α^l) (e.strength a l i) (j-i)) (e.flow a l i j) := by
  rw [strength,level_next,Nat.add_sub_of_le hij,level_delay _ _ _ (hl.trans hij)]
  exact e.reads.follows a _ _ (by omega) (by omega)

lemma flow_bounds (hl : l ≤ i) (hij : i ≤ j) (hj : j ≤ T) :
    m.b*m.α^(j-i) ≤ (e.flow a l i j).r ∧ (e.flow a l i j).r ≤ m.α^(j-i)/m.b :=
  (e.state_band a hl (hij.trans hj)).node_bounds (e.flow_cut a hl hij hj)

lemma strength_next (l : ℕ) (hij : i ≤ j) :
    m.scaleAt (e.strength a l i) (j-i) (e.flow a l i j) = e.strength a l j := by
  rw [strength,flow,scale_next,Nat.add_sub_of_le hij];rfl

lemma state_next (l : ℕ) (hij : i ≤ j) :
    push (word m.φ (frag a.2 i (j-i))) (e.flow a l i j) (e.state a l i) =
      e.state a l j := by
  have hx := pre_plus a.2 i (j-i)
  rw [Nat.add_sub_of_le hij] at hx
  apply emb_ext
  intro x
  rw [state,state,ev_push,ev_push,ev_push,hx,word_act_cat,flow,part_back]

lemma flow_cat (l i j k : ℕ) :
    (e.flow a l i j).chain (e.flow a l j k) = e.flow a l i k :=
  part_mul _ _ _

end Book
end World
end WeakEmbeddings
