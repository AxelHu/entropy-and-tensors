import WeakEmbeddings.World
import WeakEmbeddings.Factor

/-! Scalar register, stopping ratios and block normalization. -/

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

def level (m : World E F A) (θ ρ : ℝ) (n : ℕ) := ρ*m.α^n/θ

def scaleAt (m : World E F A) (ρ : ℝ) (n : ℕ) (p : Sim F) := ρ*m.α^n/p.r

variable {p q : Sim F} {b : ℝ}

lemma Band.pos (h : Band θ ρ b) : 0 < ρ := h.positive.trans_le h.lo

lemma Band.top (h : Band θ ρ b) (hb : 0 < b) : ρ ≤ 1/b :=
  h.hi.trans (div_le_div_of_nonneg_right h.small hb.le)

lemma Band.delay (h : Band θ ρ m.b) (l : ℕ) :
    Band (θ*m.α^l) (ρ*m.α^l) m.b := by
  have hp := m.apow l
  refine ⟨mul_pos h.positive hp,mul_le_one₀ h.small hp.le (m.ale _),
    mul_le_mul_of_nonneg_right h.lo hp.le,?_⟩
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right h.hi hp.le

lemma Band.lev (h : Band θ ρ m.b) (n : ℕ) :
    m.α^n ≤ m.level θ ρ n ∧ m.level θ ρ n ≤ m.α^n/m.b := by
  rw [level]
  constructor
  · rw [le_div_iff₀ h.positive,mul_comm]
    exact mul_le_mul_of_nonneg_right h.lo (m.apow _).le
  rw [div_le_div_iff₀ h.positive m.bp,mul_right_comm,mul_comm _ θ]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ m.bp).mp h.hi) (m.apow _).le

lemma Band.lev_pos (h : Band θ ρ m.b) (n : ℕ) : 0 < m.level θ ρ n :=
  (m.apow _).trans_le (h.lev n).1

lemma Band.anti (h : Band θ ρ m.b) : Antitone (m.level θ ρ) :=
  fun _ _ hij => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (m.pow_antitone hij) h.pos.le) h.positive.le

lemma Band.lev_zero (h : Band θ ρ m.b) : 1 ≤ m.level θ ρ 0 := by
  simpa using (h.lev 0).1

lemma Band.lev_lt (h : Band θ ρ m.b) (hn : 0 < n) : m.level θ ρ n < 1 := by
  apply (h.lev n).2.trans_lt
  rw [div_lt_one m.bp]
  exact (m.pow_antitone (show 1 ≤ n from hn)).trans_lt (by simpa using m.ab)

lemma Band.node_bounds (h : Band θ ρ m.b) (hp : Node m.ψ (m.level θ ρ n) p) :
    m.b*m.α^n ≤ p.r ∧ p.r ≤ m.α^n/m.b := by
  refine ⟨?_,hp.upper.trans (h.lev n).2⟩
  by_cases hn : n = 0
  · subst n
    simpa [hp.top h.lev_zero] using m.blt.le
  exact (mul_le_mul_of_nonneg_left (h.lev n).1 m.bp.le).trans
    (hp.lower m.lo (h.lev_lt (Nat.pos_of_ne_zero hn))).le

lemma Band.next (h : Band θ ρ m.b) (hp : Node m.ψ (m.level θ ρ n) p) :
    Band θ (m.scaleAt ρ n p) m.b := by
  by_cases hn : n = 0
  · subst n
    simpa [scaleAt,hp.top h.lev_zero] using h
  refine ⟨h.positive,h.small,?_,?_⟩
  · rw [scaleAt,le_div_iff₀ p.pos,mul_comm]
    exact (le_div_iff₀ h.positive).mp hp.upper
  rw [scaleAt,div_le_div_iff₀ p.pos m.bp,mul_comm θ,mul_comm _ m.b]
  have hh := hp.lower m.lo (h.lev_lt (Nat.pos_of_ne_zero hn))
  rw [level,← mul_div_assoc] at hh
  exact ((div_lt_iff₀ h.positive).mp hh).le

lemma level_next (m : World E F A) (θ ρ : ℝ) (i j : ℕ) (p : Sim F) :
    m.level θ (m.scaleAt ρ i p) j = m.level θ ρ (i+j)/p.r := by
  rw [level,scaleAt,level,pow_add];ring

lemma scale_next (m : World E F A) (ρ : ℝ) (i j : ℕ) (p q : Sim F) :
    m.scaleAt (m.scaleAt ρ i p) j (part p q) = m.scaleAt ρ (i+j) q := by
  rw [scaleAt,scaleAt,scaleAt,part_r,pow_add]
  field_simp [p.ne,q.ne]

lemma level_delay (m : World E F A) (θ ρ : ℝ) {i l : ℕ} (h : l ≤ i) :
    m.level (θ*m.α^l) ρ i = m.level θ ρ (i-l) := by
  have he : m.α^i = m.α^(i-l)*m.α^l := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [level,level,he,← mul_assoc,mul_div_mul_right _ _ (m.apow _).ne']

end World

end WeakEmbeddings
