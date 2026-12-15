import WeakEmbeddings.Record

/-! A replacement at the current start; its guard, not its assigned address, certifies the new chain. -/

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

lemma replace (h : m.Plan l K L R P δ ε) (hc : c ≤ L)
    (hl : l ≤ i) (hi : i+n+R ≤ t) (ht : t ≤ T)
    {w : F} (hw : e.Change a l i n t K δ w)
    (hz : e.Record a l (i+n) t j K R c δ ε x) :
    e.Record a l i t j K 0 (c+1) δ ε (w+x) := by
  obtain ⟨v,p,hv,hp,hp',hg,hn,rfl⟩ := hw
  obtain ⟨hx,u,q,hu,ha,hr,hq,hc',he⟩ := hz
  have hb := (e.flow_bounds a (by omega : l ≤ i+n) (by omega : i+n ≤ t) ht).1
  refine ⟨?_,v++u,p.chain q,?_,?_,?_,?_,?_,?_⟩
  · apply (norm_add_le _ _).trans
    apply (add_le_add (impulse_size hb hn (m.src.maps_word _ m.hz)) hx).trans
    push_cast
    exact le_of_eq (by ring)
  · rw [List.length_append,hv,hu]
    omega
  · exact ⟨[],_,_,rfl,rfl,rfl⟩
  · rw [chain_r,hp,hr,← chain_r,e.flow_cat]
  · rw [← e.flow_cat a l i (i+n) t,Nat.cast_add,Nat.cast_one,
      show ((c:ℝ)+1)*δ = δ+c*δ by ring]
    exact turns_chain hp' hq
  · obtain ⟨he',hs'⟩ := h.tiny hc
    have hh := (le_min_iff.mp hs').1
    exact e.conveys_pre a h (by omega) hi ht hr
      (proximity (he m.z m.hz) hx (he'.trans hh) hh) hc' hg (hn m.z m.hz)
  intro y hy
  have htr := hq.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) h.angle.le)
  have hb' := h.perturb hb hn ha hr htr hy
  rw [push_word,delta_triangle _ (push (word m.φ u) q (e.state a l (i+n))),
    Nat.cast_add,Nat.cast_one,show ((c:ℝ)+1)*ε = ε+c*ε by ring]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add hb' (he y hy))

end Book
end World
end WeakEmbeddings
