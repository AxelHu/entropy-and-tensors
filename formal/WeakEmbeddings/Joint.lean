import WeakEmbeddings.Replace
import WeakEmbeddings.Schedule

/-! The last modified endpoint depends on the chosen set of starts, never on the particular summands. -/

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


def finish (s n : ℕ) (I : Finset ℕ) := s ⊔ I.sup (fun i => i+n)

lemma finish_add {I : Finset ℕ} (hs : s ≤ i) :
    finish s n (insert i I) = finish (i+n) n I := by
  rw [finish,finish,sup_insert,← sup_assoc,sup_eq_right.mpr (show s ≤ i+n by omega)]

lemma finish_ge (s n : ℕ) (I : Finset ℕ) : s ≤ finish s n I := le_sup_left

lemma finish_le {I : Finset ℕ} (hs : s ≤ t) (h : Model.Schedule n R t I) :
    finish s n I ≤ t := by
  apply sup_le hs
  exact Finset.sup_le (fun i hi => by have := h.live i hi;omega)

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {I : Finset ℕ} {J U V : ℕ}
open scoped Pointwise

lemma sums_ne (ha : ∀ i ∈ I, e.Uses a l H W n i) (t K : ℕ) (δ : ℝ) :
    (∑ i ∈ I, e.offer a l H n i t δ K).Nonempty := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (e.offer_ne a (ha i (mem_insert_self _ _)) t δ K).add
      (ih (fun _ h => ha _ (mem_insert_of_mem h)))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma joint (hp : m.Plan l K L R P δ ε)
    (h : Model.Schedule n R t I) (hc : #I ≤ L) (ht : t ≤ T)
    (hs : l ≤ s) (hn : s+d ≤ t) (hh : t ≤ s+(H-l)) (hH : l ≤ H)
    (hb : ∀ i ∈ I, s+d ≤ i) (ha : ∀ i ∈ I, e.Uses a l H W n i)
    (hx : x ∈ ∑ i ∈ I, e.offer a l H n i t δ K) :
    e.Record a l s t (finish s n I) K d #I δ ε x := by
  induction I using Finset.induction_on_min generalizing s d x with
  | empty =>
    rw [sum_empty,mem_zero] at hx
    rw [hx,card_empty,show finish s n ∅ = s by simp [finish]]
    exact e.begin_record a hn l K δ ε
  | insert i I hi ih =>
    have hin : i ∉ I := fun hn => (hi i hn).false
    rw [sum_insert hin,mem_add] at hx
    obtain ⟨z,hz,y,hy,rfl⟩ := hx
    have hm := mem_insert_self i I
    have hl := h.live _ hm
    have hb' := hb _ hm
    have hs' : ∀ j ∈ I, i+n+R ≤ j :=
      fun j hj => h.apart i hm j (mem_insert_of_mem hj) (hi _ hj)
    rw [card_insert_of_notMem hin] at hc ⊢
    have hc' : #I ≤ L := by omega
    have hi' := ih (h.sub (subset_insert _ _)) hc' (by omega) hl
      (by omega) hs' (fun _ h => ha _ (mem_insert_of_mem h)) hy
    have hu := e.replace a hp hc' (by omega : l ≤ i) hl ht
      (e.offer_change a (ha _ hm) (by omega) hp.angle hz) hi'
    rw [finish_add (by omega : s ≤ i)]
    exact e.pad a hp hc hs hb' (by omega) ht (ha _ hm).1.1.2.2.1 (by omega) hu

end Book
end World
end WeakEmbeddings
