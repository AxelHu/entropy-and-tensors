import CommutingGraph.Approximation

/-! One-sided separation and central-index rigidity from an explicit two-step budget. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

def limit (b p v e : ℕ) := bound p (factor b p v e) v

def margin (b p v e : ℕ) := radius b (limit b p v e ^ v * p ^ e)

lemma limit_pos {b p v : ℕ} (hb : 0 < b) (hp : 0 < p) (hv : 0 < v) (e : ℕ) :
    0 < limit b p v e := bound_pos hp (factor_pos hb hp hv e) _

lemma margin_pos {b p v : ℕ} (hb : 0 < b) (hp : 0 < p) (hv : 0 < v) (e : ℕ) :
    0 < margin b p v e := radius_pos hb
      (Nat.mul_pos (Nat.pow_pos (limit_pos hb hp hv e)) (Nat.pow_pos hp))

variable [Fintype V] {E : Finset (V × V)} {K : Subgroup H} [K.Normal] {a b p : ℕ}

omit [DecidableEq V] in
lemma order_pos (he : E.Nonempty) : 0 < Fintype.card V :=
  Fintype.card_pos_iff.mpr ⟨he.choose.1⟩

theorem graph_gap (h : Two K) (hp : budget K ≤ p)
    (he : E.Nonempty) (hs : Simple E) (hc : Covered E) (hb : 0 < b)
    (ha : density H E ≤ a / (b:ℝ))
    (hg : a / (b:ℝ) - density H E < margin b p (Fintype.card V) E.card) :
    density H E = a / (b:ℝ) ∧ (center H).index ≤ limit b p (Fintype.card V) E.card := by
  have hv := order_pos he
  have hp' := (budget_pos K).trans_le hp
  obtain ⟨U,hu,hr,hi⟩ := adaptive_search h hp (factor_pos hb hp' hv E.card) hv
  obtain ⟨h₁,h₂,h₃⟩ := ready_bound h hu hr hs hc
  have hd := base_pos U ⁅U,K⁆ E
  have hg' := hg.trans_le (radius_mono hb hd (base_bound hp hu hi E))
  have hu' := h₂.trans ((factor_eq hb hp' hv (idx_pos U) (e:=E.card)).le.trans
    (radius_mono hb hd (base_bound hp hu le_rfl E)))
  obtain ⟨hm,hq⟩ := snap hb hd (grid (core_stable h hu) (core_period hu) E)
    h₁ hu' ha hg'
  exact ⟨hq,(idx_mono (h₃ he hm)).trans hi⟩

theorem graph_bound (h : Two K) (hp : budget K ≤ p)
    (he : E.Nonempty) (hs : Simple E) (hc : Covered E) (hb : 0 < b)
    (ha : density H E = a / (b:ℝ)) :
    (center H).index ≤ limit b p (Fintype.card V) E.card := by
  refine (graph_gap h hp he hs hc hb ha.le ?_).2
  rw [ha,sub_self]
  exact margin_pos hb ((budget_pos K).trans_le hp) (order_pos he) _

end CommutingGraph
