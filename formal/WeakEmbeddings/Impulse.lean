import WeakEmbeddings.Plan

/-! One separated terminal increment and its error under replacement of the suffix. -/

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


lemma turns_chain {q' p' : Sim F} (h : Turns q p δ) (h' : Turns q' p' ε) :
    Turns (q.chain q') (p.chain p') (δ + ε) := by
  intro x
  change dist (q'.U.symm (q.U.symm x)) (p'.U.symm (p.U.symm x)) ≤ _
  rw [add_mul]
  exact (dist_triangle _ (q'.U.symm (p.U.symm x)) _).trans
    (add_le_add (by rw [q'.U.symm.isometry.dist_eq]; exact h x)
      (by simpa only [LinearIsometryEquiv.norm_map] using h' (p.U.symm x)))

lemma aligned_bound (m : World E F A) (ha : aligned R u v)
    {x y : E} (hx : x ∈ m.X) (hy : y ∈ m.X) :
    dist ((word m.φ u).act x) ((word m.φ v).act y) ≤ m.α^R*m.D := by
  obtain ⟨a,b,c,ha,rfl,rfl⟩ := ha
  rw [word_act_cat,word_act_cat,Sim.dist_act,m.word_ratio,ha]
  exact mul_le_mul_of_nonneg_left
    (m.dx _ (m.src.maps_word b hx) _ (m.src.maps_word c hy)) (m.apow _).le

lemma impulse_scale (hb : m.b*m.α^j ≤ p.r) (K : ℕ) :
    p.r⁻¹ * m.α^(j+K) ≤ m.swing K := by
  rw [inv_mul_le_iff₀ p.pos]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (m.swing_pos K).le)
  rw [swing,pow_add]
  exact le_of_eq (by field_simp [m.bp.ne'])

lemma impulse_size (hb : m.b*m.α^j ≤ p.r) (hn : m.Near f g (m.α^(j+K)))
    {y : E} (hy : y ∈ m.X) : ‖unwind p (delta f g y)‖ ≤ m.swing K := by
  rw [norm_unwind,norm_delta]
  exact (mul_le_mul_of_nonneg_left (hn y hy) (inv_pos.mpr p.pos).le).trans
    (impulse_scale hb K)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma Plan.perturb (h : m.Plan l K L R P δ ε)
    (hb : m.b*m.α^j ≤ p.r) (hn : m.Near f g (m.α^(j+K)))
    (ha : aligned R u v) (hr : q.r = p.r) (ht : Turns q p (L*δ))
    {y : E} (hy : y ∈ m.X) :
    dist (delta (push (word m.φ u) q f) (push (word m.φ u) q g) y)
      (unwind p (delta f g ((word m.φ v).act m.z))) ≤ ε := by
  rw [delta_push]
  apply (turn_estimate hr ht _ _).trans
  refine (add_le_add ?_ (mul_le_mul_of_nonneg_left (impulse_size hb hn
    (m.src.maps_word v m.hz)) (mul_nonneg (Nat.cast_nonneg L) h.angle.le))).trans h.step
  have hv := m.variation (m.apow _).le hn (m.src.maps_word u hy) (m.src.maps_word v m.hz)
  have hc := hv.trans (mul_le_mul_of_nonneg_left (aligned_bound m ha hy m.hz)
    (mul_pos m.amp_pos (m.apow _)).le)
  apply (mul_le_mul_of_nonneg_left hc (inv_pos.mpr p.pos).le).trans
  have hb' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (impulse_scale hb K) m.amp_pos.le)
    (mul_pos (m.apow R) m.dp).le
  exact le_trans (le_of_eq (by ring)) hb'

end World
end WeakEmbeddings
