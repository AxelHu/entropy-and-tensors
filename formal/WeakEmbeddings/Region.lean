import WeakEmbeddings.Reach
import AffineEmbeddings.WordCount

/-! Uniform region for lagged normalized maps and a length budget. -/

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


variable (m)

def delay : ℕ := (exists_pow_lt_of_lt_one m.ap m.Mlt).choose

lemma delayed (n : ℕ) : m.M^(m.delay*n) ≤ m.α^n := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg m.mp.le _)
    (exists_pow_lt_of_lt_one m.ap m.Mlt).choose_spec.le _

def through (u : List Bool) (v : List A) := push (word m.φ u) (word m.ψ v)

def xBound : ℝ := m.src.cp.isBounded.exists_pos_norm_le.choose
def yBound : ℝ := m.dst.cp.isBounded.exists_pos_norm_le.choose

lemma x_le {x : E} (hx : x ∈ m.X) : ‖x‖ ≤ m.xBound :=
  m.src.cp.isBounded.exists_pos_norm_le.choose_spec.2 _ hx
lemma y_le {y : F} (hy : y ∈ m.Y) : ‖y‖ ≤ m.yBound :=
  m.dst.cp.isBounded.exists_pos_norm_le.choose_spec.2 _ hy

def admissible : Set (Emb E F) :=
    Metric.closedBall (0 : E →L[ℝ] F) (1/m.b) ×ˢ
      Metric.closedBall (0:F) (m.yBound + (1/m.b)*m.xBound)

lemma compact_admissible [FiniteDimensional ℝ F] : IsCompact m.admissible := by
  letI := m.dimE
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

variable {m}
lemma bounds_region {f : Emb E F} (hf : m.Bounds ρ f) (hp : 0 < ρ)
    (hr : ρ ≤ 1/m.b) {x : E} (hx : x ∈ m.X) (hy : ev f x ∈ m.Y) :
    f ∈ m.admissible := by
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact (f.1.opNorm_le_bound hp.le hf.upper).trans hr
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (norm_le_norm_add_norm_sub (ev f x) f.2).trans
  apply add_le_add (m.y_le hy)
  rw [ev,add_sub_cancel_left]
  exact (hf.upper _).trans (mul_le_mul hr (m.x_le hx) (norm_nonneg _) (hp.le.trans hr))

lemma short_node [Fintype A] (hb : Band θ ρ m.b) {q : Sim F}
    (hc : Node m.ψ (m.level θ ρ n) q) (hd : n ≤ d) :
    ∃ v ∈ short A (m.delay*d), word m.ψ v = q := by
  obtain ⟨v,hv,rfl⟩ := hc
  exact ⟨v,mem_short.mpr (hv.length m.up ((m.delayed d).trans
    ((m.pow_antitone hd).trans (hb.lev n).1))),rfl⟩

namespace Book
variable (e : m.Book θ T B) (a : Page B T)

lemma admissible (hl : l ≤ i) (hi : i ≤ T) : e.state a l i ∈ m.admissible :=
  bounds_region (e.state_bounds a l i) (e.state_band a hl hi).pos
    ((e.state_band a hl hi).top m.bp) (e.tail_in a i) (e.state_tail a l hi)

lemma short_flow [Fintype A] (hl : l ≤ i) (hij : i ≤ j) (hj : j ≤ T)
    (hd : j-i ≤ d) :
    ∃ v ∈ short A (m.delay*d), word m.ψ v = e.flow a l i j :=
  short_node (e.state_band a hl (hij.trans hj)) (e.flow_cut a hl hij hj) hd

end Book
end World
end WeakEmbeddings
