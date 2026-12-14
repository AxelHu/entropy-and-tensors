import CommutingGraph.Neumann

/-! Fixed positive rational commuting-label probability forces a bounded central quotient. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

variable [Fintype V] {E : Finset (V × V)} {a b p : ℕ}

def gapSize (b p v e : ℕ) := min (radius b 1) (margin b p v e)

lemma gapSize_pos {v e : ℕ} (hb : 0 < b) (hp : 0 < p) (hv : 0 < v) :
    0 < gapSize b p v e :=
  lt_min (radius_pos hb (by decide)) (margin_pos hb hp hv e)

lemma elementary_pos (hb : 0 < b) : 0 < elementary b :=
  Nat.mul_pos (Nat.pow_pos hb) (Nat.factorial_pos _)

lemma enough (ha : 0 < a) (hb : 0 < b) : (b:ℝ)⁻¹ ≤ a / (b:ℝ) := by
  rw [←one_div]
  exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr ha) (by positivity)

lemma near_cp (he : E.Nonempty) (hs : Simple E) (ha : 0 < a) (hb : 0 < b)
    (hg : a / (b:ℝ) - density H E < gapSize b p (Fintype.card V) E.card) :
    ((2*b:ℕ):ℝ)⁻¹ ≤ commProb H := by
  have hm := hg.trans_le (min_le_left _ _)
  have hi : ((2*b:ℕ):ℝ)⁻¹ = radius b 1 := by simp [radius]
  have hr : 2 * radius b 1 = (b:ℝ)⁻¹ := by unfold radius;push_cast;field_simp
  rw [hi]
  linarith [enough ha hb,density_le_cp (H:=H) he hs]

theorem rigidity (he : E.Nonempty) (hs : Simple E) (hc : Covered E)
    (ha : 0 < a) (hb : 0 < b) (hq : density H E = a / (b:ℝ)) :
    (center H).index ≤ limit b (elementary b) (Fintype.card V) E.card := by
  have ht := (enough ha hb).trans (hq.ge.trans (density_le_cp he hs))
  obtain ⟨K,_,hk,hp⟩ := elementary_budget hb ht
  exact graph_bound hk hp he hs hc hb hq

theorem rigidity_from_fitting (he : E.Nonempty) (hs : Simple E) (hc : Covered E)
    (ha : 0 < a) (hb : 0 < b) (hq : density H E = a / (b:ℝ)) (h : FittingInput H) :
    (center H).index ≤ limit b (b^16) (Fintype.card V) E.card := by
  have ht := (enough ha hb).trans (hq.ge.trans (density_le_cp he hs))
  obtain ⟨K,_,hk,hp⟩ := polynomial_budget hb ht h
  exact graph_bound hk hp he hs hc hb hq

theorem below (he : E.Nonempty) (hs : Simple E) (hc : Covered E) (ha : 0 < a)
    (hb : 0 < b) (hq : density H E < a / (b:ℝ)) :
    gapSize b (elementary (2*b)) (Fintype.card V) E.card ≤ a / (b:ℝ) - density H E := by
  by_contra! hg
  obtain ⟨K,_,hk,hp⟩ := elementary_budget (by positivity) (near_cp he hs ha hb hg)
  exact hq.ne (graph_gap hk hp he hs hc hb hq.le (hg.trans_le (min_le_right _ _))).1

theorem below_from_fitting (he : E.Nonempty) (hs : Simple E) (hc : Covered E) (ha : 0 < a)
    (hb : 0 < b) (hq : density H E < a / (b:ℝ)) (h : FittingInput H) :
    gapSize b ((2*b)^16) (Fintype.card V) E.card ≤ a / (b:ℝ) - density H E := by
  by_contra! hg
  obtain ⟨K,_,hk,hp⟩ := polynomial_budget (by positivity) (near_cp he hs ha hb hg) h
  exact hq.ne (graph_gap hk hp he hs hc hb hq.le (hg.trans_le (min_le_right _ _))).1

end CommutingGraph
