import AffineEmbeddings.Record

/-! Realization of every term of the Minkowski sum by a modified pair of words. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}
variable {d K i a R J M U : ℕ}
variable {L W : ℕ} {ε : ℝ} {I : Finset ℕ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
open scoped Pointwise
variable {H b : ℕ} {ω : Bits T} {x : F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma offer_sum_ne (p : m.Palette δ) (s : m.State) (ω : Bits T) (t n K : ℕ) (I : Finset ℕ) :
    (∑ i ∈ I, offer p s ω t n K i).Nonempty := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact (noise_ne _ _ _ _ _ _).add ih

lemma Plan.joint (hp : m.Plan K L R W δ ε)
    (h : Schedule n R t I) (hc : #I ≤ L) (ht : b+H ≤ t) (hh : ∀ i ∈ I, b+H ≤ i)
    (hx : x ∈ ∑ i ∈ I, offer p s ω t n K i) :
    Record (atDay s ω b) (frag ω b (t-b)) K H #I δ ε x := by
  induction I using Finset.induction_on_min generalizing b H x with
  | empty =>
    rw [sum_empty,mem_zero] at hx
    rw [hx,card_empty]
    exact Record.base _ _ _ _ _ (by rw [frag_length]; omega)
  | insert i I hi ih =>
    have hin : i ∉ I := fun hn => (hi i hn).false
    rw [sum_insert hin,mem_add] at hx
    obtain ⟨z,hz,y,hy,rfl⟩ := hx
    have hm := mem_insert_self i I
    have hl := h.live _ hm
    have hb := hh _ hm
    have hs : ∀ j ∈ I, i+n+R ≤ j :=
      fun j hj => h.apart i hm j (mem_insert_of_mem hj) (hi _ hj)
    rw [card_insert_of_notMem hin] at hc ⊢
    have hc' : #I ≤ L := by omega
    have hi' := ih (h.sub (subset_insert _ _)) hc' hl hs hy
    rw [today s ω i n] at hi'
    obtain ⟨v,hv,rfl⟩ := noise_rep hz
    have hu := hp.replace hc' hv (frag_length ω (i+n) (t-(i+n))) hi'
    have ha : frag ω i (t-i) = List.ofFn (block ω i n) ++ frag ω (i+n) (t-(i+n)) := by
      calc
        _ = frag ω i (n + (t-(i+n))) := by congr 1;omega
        _ = _ := frag_cat _ _ _ _
    rw [← ha] at hu
    rw [frag_break ω (j:=i) (by omega) (by omega)]
    refine Record.pad (i:=0) _ (by rw [frag_length];omega) ?_
    rwa [← atDay_interval s ω (show b ≤ i by omega)]

lemma Plan.realize (hp : m.Plan K L R W δ ε)
    (h : Schedule n R t I) (hc : #I ≤ L)
    (hx : x ∈ ∑ i ∈ I, offer p s ω t n K i) :
    Record s (frag ω 0 t) K 0 #I δ ε x := by
  have he := hp.joint (b:=0) (H:=0) h hc (by omega) (fun _ _ => by omega) hx
  have hs : atDay s ω 0 = s := by
    change s.step [] = s
    unfold State.step
    have hh : push (Sim.unit E) (Sim.unit F) s.emb = s.emb := by
      apply emb_ext
      intro x
      simp [ev_push]
    simp [sizeAt,through,hh]
  rwa [hs,Nat.sub_zero] at he

end Model
end AffineEmbeddings
