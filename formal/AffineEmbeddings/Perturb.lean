import AffineEmbeddings.Plan

/-! Displacements from any one block agree at every point of the whole source. -/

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
variable {l l' : List Bool} {L W : ℕ} {ε : ℝ}

lemma norm_delta (f g : Emb E F) (x : E) :
    ‖delta f g x‖ = dist (ev f x) (ev g x) := (dist_eq_norm _ _).symm

lemma swing_estimate (s : m.State) (u : Bits n) (K : ℕ) (hl : l.length = a) :
    (s.follow u l).r⁻¹ * (m.D*m.α^(a+K)) ≤ m.swing K := by
  have hb : m.b*m.α^a ≤ (s.follow u l).r := by rw [← hl]; exact ((s.fin u).scale _).1
  rw [inv_mul_le_iff₀ (s.follow u l).pos]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (swing_pos m K).le)
  rw [swing,pow_add]
  have hp := m.bp
  exact le_of_eq (by field_simp)

lemma effect_size (h : label p s (a+K) v = label p s (a+K) u) (hl : l.length = a) :
    ‖effect s u l v‖ ≤ m.swing K := by
  have hh := (label_data h).2.2 _ (m.src.maps_word l m.hz)
  rw [effect,norm_smul_of_nonneg (inv_pos.mpr (s.follow u l).pos).le,
    LinearIsometryEquiv.norm_map,norm_delta]
  exact (mul_le_mul_of_nonneg_left hh (inv_pos.mpr (s.follow u l).pos).le).trans
    (swing_estimate s u K hl)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma Plan.perturb (hp : m.Plan K L R W δ ε)
    (h : label p s (a+K) v = label p s (a+K) u) (hl : l.length = a)
    (ha : aligned R l' l) {q' : Sim F}
    (hr : q'.r = (s.follow u l).r) (ht : Turns q' (s.follow u l) (L*δ))
    {x : E} (hx : x ∈ m.X) :
    dist (delta (push (word m.φ l') q' (s.fin v).emb)
                (push (word m.φ l') q' (s.fin u).emb) x) (effect s u l v) ≤ ε := by
  rw [delta_push]
  apply (turn_estimate hr ht _ _).trans
  refine (add_le_add ?_ (mul_le_mul_of_nonneg_left (effect_size h hl)
    (mul_nonneg (Nat.cast_nonneg L) hp.angle.le))).trans hp.step
  have hv := m.variation (mul_pos m.dp (m.apow _)).le
    (label_data h).2.2 (m.src.maps_word l' hx) (m.src.maps_word l m.hz)
  have hc := hv.trans (mul_le_mul_of_nonneg_left (ha.dist m hx m.hz)
    (mul_pos m.amp_pos (mul_pos m.dp (m.apow _))).le)
  apply (mul_le_mul_of_nonneg_left hc (inv_pos.mpr (s.follow u l).pos).le).trans
  have hv' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (swing_estimate s u K hl) m.amp_pos.le)
    (mul_pos (m.apow R) m.dp).le
  exact le_trans (le_of_eq (by ring)) hv'

end Model
end AffineEmbeddings
