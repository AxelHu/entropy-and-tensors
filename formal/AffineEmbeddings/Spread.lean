import AffineEmbeddings.Tube

/-! Parallelism and separated initial anchors survive common histories. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable (m : Model E F A)

def margin : ℕ :=
  (exists_pow_lt_of_lt_one (div_pos m.bp (by norm_num : (0:ℝ)<8)) m.alt).choose

lemma margin_spec : m.α^m.margin < m.b / 8 :=
  (exists_pow_lt_of_lt_one (div_pos m.bp (by norm_num : (0:ℝ)<8)) m.alt).choose_spec

variable {m} {s t : m.State} {u : List Bool} {n T : ℕ} {P : Finset m.State}

lemma State.common_size (he : s.size = t.size) (h : s.emit u = t.emit u) :
    (s.step u).size = (t.step u).size := by rw [step_size,step_size,h,he]

lemma Pool.small {u : List Bool} (h : m.Pool T P) (hs : s ∈ P) (ht : t ∈ P)
    (he : s.emit u = t.emit u) (hw : n + m.margin + u.length ≤ T) :
    Osc m.X (s.step u).emb (t.step u).emb (m.unit n/32) := by
  rw [State.step_emb,State.step_emb,he]
  apply ((h.tube _ hs _ ht).push (m.src.maps_word u) _).mono
  rw [div_le_iff₀ (word m.ψ (t.emit u)).pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left (t.scale u).1
    (div_nonneg (m.unit_pos n).le (by norm_num)))
  have h₁ := m.unit_anti hw
  rw [unit_shift,unit_shift] at h₁
  have h₂ := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left m.margin_spec (m.unit_pos n)) (m.apow u.length)
  linarith only [h₁,h₂]

lemma Pool.distinct (h : m.Pool T P) (hs : s ∈ P) (ht : t ∈ P)
    (he : s.emit u = t.emit u) (h₁ : s ≠ t) (hw : T ≤ n + u.length) :
    m.unit n * m.b / 2 ≤ dist (s.step u).anchor (t.step u).anchor := by
  have h₀ := h.apart _ hs _ ht h₁
  have hshift := (h.tube _ hs _ ht).shift m.hz (m.src.maps_word u m.hz)
  change m.unit T ≤ dist (ev s.emb m.z) (ev t.emb m.z) at h₀
  rw [State.anchor,State.anchor,State.step_act,State.step_act,he,Sim.dist_back,
    le_inv_mul_iff₀ (word _ _).pos]
  have h₂ := mul_le_mul_of_nonneg_right (t.scale u).2
    (show 0 ≤ m.unit n * m.b / 2 by exact (div_pos (mul_pos (m.unit_pos n) m.bp) (by norm_num)).le)
  have h₃ : m.α^u.length/m.b * (m.unit n*m.b/2) = m.unit (n+u.length)/2 := by
    rw [unit_shift]
    field_simp [m.bp.ne']
  rw [h₃] at h₂
  linarith only [h₂,h₀,hshift,m.unit_anti hw,m.unit_pos T]

lemma Pool.branches (h : m.Pool T P) (hs : s ∈ P) (ht : t ∈ P)
    (he : s.emit u = t.emit u) {v : List Bool} (hw : v.length + m.margin + u.length ≤ T)
    (hd : dist (s.step u).anchor (t.step u).anchor ≤ 2 * (2*m.unit v.length)) :
    s.emit (u++v) = t.emit (u++v) := by
  rw [State.emit_cat,State.emit_cat,he]
  apply congrArg
  have hshift := (h.small hs ht he hw).shift (m.src.maps_word v m.hz) m.hz
  have hsize := State.common_size (h.same _ hs _ ht) he
  have hv := (s.step u).cut v
  rw [hsize] at hv
  apply ((s.step u).location v m.hz).inj ((t.step u).location v m.hz)
    hv ((t.step u).cut v) m.dst m.gap m.gp
  apply le_trans _ (mul_le_mul_of_nonneg_left ((t.step u).radius_bounds v).1 m.gp.le)
  change dist (ev (s.step u).emb m.z) (ev (t.step u).emb m.z) ≤ _ at hd
  have hu : m.g*m.α^v.length = 8*m.unit v.length := by rw [unit]; ring
  rw [hu]
  linarith only [hd,hshift,m.unit_pos v.length]

end Model

end AffineEmbeddings
