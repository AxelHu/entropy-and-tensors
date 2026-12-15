import WeakEmbeddings.Reuse

/-! Pick the first active start, or the terminal time itself when no summands are requested. -/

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


variable {I : Finset ℕ}

def Current (l H W V n t : ℕ) (I : Finset ℕ) :=
  ∀ i ∈ I, t ≤ i+V ∧ e.Uses a l H W n i

lemma current_strip (l H W n U R J t k : ℕ) :
    e.Current a l H W (n+R+J) n t (e.strip a l H W n U R J t k) := by
  intro i hi
  obtain ⟨_,_,ht,hu⟩ := mem_filter.mp (mem_filter.mp hi).1
  exact ⟨by omega, hu⟩

lemma start_exists (ht : t+W ≤ T) (hr : l ≤ R) (hh : V+l ≤ H)
    (hs : Model.Schedule n R t I) (ha : e.Current a l H W V n t I)
    (h : I.Nonempty ∨ e.Clear a l H W V t) :
    ∃ s, l ≤ s ∧ s ≤ t ∧ t ≤ s+V ∧ (∀ i ∈ I, s ≤ i) ∧
      ∀ b ∈ e.peers a l H W V t, m.Hits (e.state b l s) W := by
  rcases I.eq_empty_or_nonempty with he|he
  · have hc := h.resolve_left (by simp [he])
    refine ⟨t,hc.1,le_rfl,by omega,by simp [he],?_⟩
    intro b hb
    have hq := (e.relates a hb).2.1.mpr hc
    exact e.enters_self b (by omega : l ≤ H) ht hq.2.1 (hq.2.2 t le_rfl (by omega))
  let s := I.min' he
  have h₁ : s ∈ I := I.min'_mem he
  obtain ⟨h₂,h₃⟩ := ha s h₁
  have h₄ := hs.live _ h₁
  have h₅ := h₃.1.1
  refine ⟨s,h₅.1,by omega,h₂,fun _ h => I.min'_le _ h,?_⟩
  intro b hb
  obtain ⟨h₆,h₇,h₈⟩ := e.relates a hb
  apply e.enters_peer a (by omega : l ≤ H) ht (by omega) h₆ h₅.2.2.1
  by_cases hy : e.Clear a l H W V t
  · exact (h₇.mpr hy).2.2 s (by omega) h₂
  rw [h₈ hy]
  exact h₅.2.2.2

end Book
end World
end WeakEmbeddings
