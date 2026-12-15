import AffineEmbeddings.Normalize

/-! Reading any source word at once gives the same state as successive reads. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
namespace State
variable {m : Model E F A} (s : m.State)

def emit (u : List Bool) := m.trace s.size s.emb u

lemma cut (u : List Bool) : Cut m.ψ (m.radius s.size u) (s.emit u) :=
  s.law.fits.trace_cut s.pos u

lemma location (u : List Bool) {x : E} (hx : x ∈ m.X) :
    cyl m.ψ m.Y (s.emit u) (ev s.emb ((word m.φ u).act x)) :=
  s.law.fits.trace_cyl s.pos s.law.upper u hx

lemma radius_bounds (u : List Bool) :
    m.α^u.length ≤ m.radius s.size u ∧ m.radius s.size u ≤ m.α^u.length / m.b := by
  rw [radius,m.word_ratio]
  constructor
  · rw [le_div_iff₀ m.rp,mul_comm]
    exact mul_le_mul_of_nonneg_right s.law.low (m.apow _).le
  rw [div_le_div_iff₀ m.rp m.bp,mul_right_comm,mul_comm _ m.r]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ m.bp).mp s.law.high) (m.apow _).le

lemma small {u : List Bool} (h : u ≠ []) : m.radius s.size u < 1 := by
  apply (s.radius_bounds u).2.trans_lt
  rw [div_lt_one m.bp]
  have hl : 1 ≤ u.length := List.length_pos_iff.mpr h
  exact (m.pow_antitone hl).trans_lt (by simpa using m.ab)

@[simp] lemma emit_nil : s.emit [] = [] := by
  have h := s.cut []
  have hm := (s.radius_bounds []).1
  rw [List.length_nil,pow_zero] at hm
  cases he : s.emit [] with
  | nil => rfl
  | cons i v => rw [he] at h; exact (h.1.not_ge hm).elim

lemma law_step (u : List Bool) :
    m.Legal (m.sizeAt s.size u (s.emit u)) (m.through u (s.emit u) s.emb) := by
  by_cases hu : u = []
  · subst u
    have ht : m.through [] [] s.emb = s.emb := by
      apply emb_ext
      intro x
      simp [through,ev_push]
    rw [emit_nil,ht,sizeAt,word_r_nil,word_r_nil,mul_one,div_one]
    exact s.law
  exact start s.pos s.law.fits s.law.upper s.law.lower (s.small hu)

def step (u : List Bool) : m.State :=
  ⟨m.sizeAt s.size u (s.emit u),m.through u (s.emit u) s.emb,s.law_step u⟩

lemma step_size (u : List Bool) :
    (s.step u).size = s.size*m.α^u.length/(word m.ψ (s.emit u)).r := by
  change m.sizeAt _ _ _ = _
  rw [sizeAt,m.word_ratio]

lemma step_emb (u : List Bool) :
    (s.step u).emb = push (word m.φ u) (word m.ψ (s.emit u)) s.emb := rfl

lemma step_act (u : List Bool) (x : E) :
    ev (s.step u).emb x =
      (word m.ψ (s.emit u)).back (ev s.emb ((word m.φ u).act x)) :=
  ev_push _ _ _ _

lemma scale (u : List Bool) :
    m.b*m.α^u.length ≤ (word m.ψ (s.emit u)).r ∧
      (word m.ψ (s.emit u)).r ≤ m.α^u.length / m.b := by
  refine ⟨?_,(s.cut u).upper.trans (s.radius_bounds u).2⟩
  by_cases h : u = []
  · simpa [h] using m.blt.le
  exact (mul_le_mul_of_nonneg_left (s.radius_bounds u).1 m.bp.le).trans
    ((s.cut u).lower m.lo (s.small h)).le

lemma emit_cat (u v : List Bool) :
    s.emit (u++v) = s.emit u ++ (s.step u).emit v := by
  have hr : m.radius (s.step u).size v =
      m.radius s.size (u++v) / (word m.ψ (s.emit u)).r := by
    rw [radius,radius,step_size,word_r_cat,m.word_ratio u]
    ring
  have hm : m.radius s.size (u++v) ≤ m.radius s.size u := by
    rw [radius,radius,m.word_ratio,m.word_ratio]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (m.pow_antitone (by simp : u.length ≤ (u++v).length)) s.pos.le) m.rp.le
  have hw := (s.step u).cut v
  rw [hr] at hw
  have h := (s.step u).location v m.hz
  obtain ⟨y,hy,he⟩ := h
  rw [step_act,← word_act_cat] at he
  have hnew : cyl m.ψ m.Y (s.emit u ++ (s.step u).emit v)
      (ev s.emb ((word m.φ (u++v)).act m.z)) :=
    ⟨y,hy,by rw [word_act_cat,he,Sim.act_back]⟩
  exact (s.location (u++v) m.hz).inj hnew (s.cut _) ((s.cut _).cat hw hm)
    m.dst m.gap m.gp (by rw [dist_self]; exact (mul_pos m.gp (m.radius_pos s.pos _)).le)

lemma step_cat (u v : List Bool) : s.step (u++v) = (s.step u).step v := by
  have hsize : (s.step (u++v)).size = ((s.step u).step v).size := by
    rw [step_size,step_size,step_size,emit_cat,word_r_cat,List.length_append,pow_add]
    ring
  have hemb : (s.step (u++v)).emb = ((s.step u).step v).emb := by
    rw [step_emb,step_emb,step_emb,emit_cat,push_cat]
  cases hx : s.step (u++v)
  cases hy : (s.step u).step v
  rw [hx,hy] at hsize hemb
  simp only at hsize hemb
  congr

end State
end Model

end AffineEmbeddings
