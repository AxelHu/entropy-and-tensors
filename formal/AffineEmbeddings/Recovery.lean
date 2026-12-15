import AffineEmbeddings.Joint

/-! The gap repairs legality after the entire word has been replaced. -/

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
variable {l l' : List Bool} {q' : List A}

lemma target_small (m : Model E F A) (v : List A) : (word m.ψ v).r ≤ 1 := by
  induction v with
  | nil => exact le_rfl
  | cons a v ih =>
    rw [word_r_cons]
    exact (mul_le_of_le_one_right (m.ψ a).pos.le ih).trans (m.dst.lt a).le

lemma actual_cut (m : Model E F A) (v : List A) :
    Cut m.ψ (word m.ψ v).r v := by
  induction v with
  | nil => exact le_rfl
  | cons a v ih =>
    rw [word_r_cons,Cut]
    have hv := m.target_small v
    rw [mul_div_cancel_left₀ _ (m.ψ a).ne]
    exact ⟨(mul_le_of_le_one_right (m.ψ a).pos.le hv).trans_lt (m.dst.lt a),ih⟩

lemma return_to_Y (m : Model E F A) (v : List A) {x y : F} (hx : x ∈ m.Y) (hy : y ∈ m.Y)
    (hd : dist ((word m.ψ v).back y) x ≤ m.g) : (word m.ψ v).back y ∈ m.Y := by
  have hh : cyl m.ψ m.Y v ((word m.ψ v).act x) := ⟨x,hx,rfl⟩
  apply (hh.near (m.actual_cut v) m.dst m.up m.Mlt m.gap m.gp hy ?_).back
  have hb := mul_le_mul_of_nonneg_left hd (word m.ψ v).pos.le
  rw [← Sim.dist_act,Sim.act_back,dist_comm,mul_comm] at hb
  exact hb

lemma State.repair (s : m.State) (hl : l'.length = l.length)
    (hq : (word m.ψ q').r = (word m.ψ (s.emit l)).r)
    (h : m.Near (m.through l' q' s.emb) (s.step l).emb m.g) :
    m.Legal (s.step l).size (m.through l' q' s.emb) := by
  have hh : m.sizeAt s.size l' q' = (s.step l).size := by
    rw [sizeAt,m.word_ratio,hl,hq,State.step_size]
  have hshape := shape s.law.upper s.law.lower l' q'
  rw [hh] at hshape
  refine ⟨(s.step l).law.low,(s.step l).law.high,?_,hshape.1,hshape.2⟩
  intro x hx
  rw [through,ev_push]
  refine m.return_to_Y q' ((s.step l).law.fits _ hx) (s.law.fits _ (m.src.maps_word _ hx)) ?_
  simpa only [through,ev_push] using h x hx

end Model
end AffineEmbeddings
