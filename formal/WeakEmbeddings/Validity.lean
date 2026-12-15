import WeakEmbeddings.Options

/-! The readout table meets all tests, including separation of distinct cylinder maps. -/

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

lemma valid_desk (ha : e.gap a i H l) (hl : l ≤ i) (ht : i+n ≤ T) :
    (e.desk a l i H n).Valid θ l := by
  have hi : i ≤ T := by omega
  refine ⟨e.state_band a hl hi,e.state_bounds a l i,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨b,hb,_,_,he⟩ := e.chosen a hu
    rw [← he]
    have hh := e.flow_cut b hl (Nat.le_add_right i n) ht
    rw [Nat.add_sub_cancel_left,e.same_strength a hb ha hi] at hh
    exact hh
  · intro u hu
    obtain ⟨b,hb,hb',_,he⟩ := e.chosen a hu
    rw [e.desk_at a hb ha ht hb' he]
    exact ⟨_,e.tail_in b _,e.state_tail b l ht⟩
  · intro u hu
    obtain ⟨b,hb,hb',hg,he⟩ := e.chosen a hu
    rw [e.desk_at a hb ha ht hb' he,← he]
    exact e.protects b hl (Nat.le_add_right i n) ht hg (by omega)
  intro u hu v hv hne x hx
  obtain ⟨b,hb,hb',hg,he⟩ := e.chosen a hu
  obtain ⟨c,hc,hc',_,he'⟩ := e.chosen a hv
  by_contra! hd
  apply hne
  rw [← he,← he']
  apply e.compare b c hl ht hg ((e.same_node a hc ha hi).trans (e.same_node a hb ha hi).symm) hx
  rw [e.same_state a hb ha hi,e.same_state a hc ha hi,hb',hc']
  exact hd.le

end Book
end World
end WeakEmbeddings
