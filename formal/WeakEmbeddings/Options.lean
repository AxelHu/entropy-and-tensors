import WeakEmbeddings.Desk
import WeakEmbeddings.Distinguish

/-! Qualify a block if a completion protects its endpoint, even for continuations not used in the experiment. -/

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

def Allows (l i H : ℕ) (u : Bits n) (p : Sim F) :=
  ∃ b, e.Same a b i H ∧ block b.2 i n = u ∧ e.gap b (i+n) (n+l) l ∧
    e.flow b l i (i+n) = p

def output (l i H : ℕ) (u : Bits n) : Sim F :=
  if h : ∃ p, e.Allows a l i H u p then h.choose else Sim.unit F

def desk (l i H n : ℕ) : m.Desk n where
  ρ := e.strength a l i
  f := e.state a l i
  U := univ.filter fun u => ∃ p, e.Allows a l i H u p
  emit := e.output a l i H

variable {u : Bits n}

lemma chosen (h : u ∈ (e.desk a l i H n).U) :
    e.Allows a l i H u ((e.desk a l i H n).emit u) := by
  have hx : ∃ p, e.Allows a l i H u p := (mem_filter.mp h).2
  change e.Allows a l i H u (e.output a l i H u)
  rw [output,dif_pos hx]
  exact hx.choose_spec

lemma desk_at {b : Page B T} (hb : e.Same a b i H) (ha : e.gap a i H l)
    (ht : i+n ≤ T) (hu : block b.2 i n = u)
    (hp : e.flow b l i (i+n) = (e.desk a l i H n).emit u) :
    (e.desk a l i H n).update u = e.state b l (i+n) := by
  rw [Desk.update,← hp,← hu]
  change push _ _ (e.state a l i) = _
  rw [← e.same_state a hb ha (by omega),e.start_end]

lemma gap_shorten (hi : i ≤ T) (h : e.gap a i H l) (hh : d ≤ H) :
    e.gap a i d l :=
  h.later e.reads m.dst (by omega : i-H ≤ i-d) (by omega)

lemma accepts (h : e.gap a (i+n) H l) (hw : n+l ≤ H) (ht : i+n ≤ T) :
    block a.2 i n ∈ (e.desk a l i H n).U :=
  mem_filter.mpr ⟨mem_univ _,_,a,⟨rfl,rfl,rfl⟩,rfl,e.gap_shorten a ht h hw,rfl⟩

lemma actual (ha : e.gap a i H l) (hl : l ≤ i) (ht : i+n ≤ T)
    (h : block a.2 i n ∈ (e.desk a l i H n).U) :
    (e.desk a l i H n).emit (block a.2 i n) = e.flow a l i (i+n) := by
  obtain ⟨b,hb,hu,hg,he⟩ := e.chosen a h
  rw [← he]
  apply e.compare b a hl ht hg (e.same_node a hb ha (by omega)).symm m.hz
  rw [e.same_state a hb ha (by omega),hu,dist_self]
  exact (mul_pos (mul_pos (m.margin_pos _) m.bp) (m.apow _)).le

lemma same_desk {b : Page B T} (h : e.Same a b i H) (ha : e.gap a i H l)
    (hi : i ≤ T) (n : ℕ) : e.desk b l i H n = e.desk a l i H n := by
  have he (u : Bits n) : e.Allows b l i H u = e.Allows a l i H u := by
    funext p
    unfold Allows Same
    rw [h.1,h.2.1,h.2.2]
  have he' : (e.Allows b l i H : Bits n → Sim F → Prop) = e.Allows a l i H := funext he
  unfold desk output
  rw [e.same_state a h ha hi,e.same_strength a h ha hi,he']

end Book
end World
end WeakEmbeddings
