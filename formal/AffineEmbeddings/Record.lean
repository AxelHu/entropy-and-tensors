import AffineEmbeddings.Perturb

/-! Read replacements from right to left. Only the reference path has to be genuine. -/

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
variable {l l' : List Bool} {L W H c : ℕ} {ε : ℝ} {x : F}

def Record (s : m.State) (l : List Bool) (K H c : ℕ) (δ ε : ℝ) (x : F) : Prop :=
  ‖x‖ ≤ c*m.swing K ∧
  ∃ l' : List Bool, ∃ q : List A,
    l'.length = l.length ∧ aligned H l' l ∧
    (word m.ψ q).r = (word m.ψ (s.emit l)).r ∧
    Turns (word m.ψ q) (word m.ψ (s.emit l)) (c*δ) ∧
    ∀ y ∈ m.X, dist (delta (m.through l' q s.emb) (s.step l).emb y) x ≤ c*ε

lemma Record.base (s : m.State) (l : List Bool) (K : ℕ) (δ ε : ℝ) (h : H ≤ l.length) :
    Record s l K H 0 δ ε 0 := by
  refine ⟨by simp,l,s.emit l,rfl,aligned.refl h,rfl,?_,?_⟩
  · rw [Nat.cast_zero,zero_mul]
    exact no_turn _
  intro y _
  simp [through,State.step_emb,delta]

lemma Record.pad (a : List Bool) (ha : H ≤ a.length)
    (h : Record (s.step a) l K i c δ ε x) :
    Record s (a++l) K H c δ ε x := by
  obtain ⟨hx,l',q,hl,_,hr,ht,he⟩ := h
  refine ⟨hx,a++l',s.emit a ++ q,by simp [hl],aligned.extend ha _ _,?_,?_,?_⟩
  · rw [State.emit_cat,word_r_cat,word_r_cat,hr]
  · rw [State.emit_cat]
    simpa only [zero_add] using (no_turn (word m.ψ (s.emit a))).cat ht
  intro y hy
  rw [through,push_cat,State.step_cat]
  exact he y hy

lemma delta_triangle (f g h : Emb E F) (y : E) :
    delta f h y = delta f g y + delta g h y := by
  unfold delta
  abel

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma Plan.replace (hp : m.Plan K L R W δ ε) (hc : c ≤ L)
    (h : label p s (a+K) v = label p s (a+K) u) (hl : l.length = a)
    (h' : Record (s.fin u) l K R c δ ε x) :
    Record s (List.ofFn u ++ l) K 0 (c+1) δ ε (effect s u l v + x) := by
  obtain ⟨hx,l',q,hl',ha,hr,ht,he⟩ := h'
  obtain ⟨hs,hu,_⟩ := label_data h
  refine ⟨?_,List.ofFn v ++ l',s.out v ++ q,by simp [hl'],?_,?_,?_,?_⟩
  · apply (norm_add_le _ _).trans
    apply (add_le_add (effect_size h hl) hx).trans
    push_cast; exact le_of_eq (by ring)
  · exact ⟨[],_,_,rfl,rfl,rfl⟩
  · rw [State.emit_cat,word_r_cat,word_r_cat,hr]
    exact congrArg (· * (word m.ψ ((s.fin u).emit l)).r) hs
  · rw [State.emit_cat]
    have hturn := (p.matchU hu).cat ht
    rw [Nat.cast_add,Nat.cast_one,show ((c:ℝ)+1)*δ = δ+c*δ by ring]
    exact hturn
  intro y hy
  have htr := ht.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hp.angle.le)
  have hb := hp.perturb h hl ha hr htr hy
  rw [through,push_cat,State.step_cat]
  change dist (delta (push _ _ (s.fin v).emb) ((s.fin u).step l).emb y) _ ≤ _
  rw [delta_triangle _ (m.through l' q (s.fin u).emb),Nat.cast_add,Nat.cast_one,
    show ((c:ℝ)+1)*ε = ε+c*ε by ring]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add hb (he y hy))

end Model
end AffineEmbeddings
