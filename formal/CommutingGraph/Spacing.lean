import CommutingGraph.Scale

/-! The gap between rational grids, retaining the denominator of the smaller model. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable {V : Type*} [DecidableEq V]

def radius (b d : ℕ) : ℝ := (2 * (b:ℝ) * d)⁻¹

lemma radius_pos {b d : ℕ} (hb : 0 < b) (hd : 0 < d) : 0 < radius b d := by
  unfold radius; positivity

lemma radius_mono {b d D : ℕ} (hb : 0 < b) (hd : 0 < d) (hle : d ≤ D) :
    radius b D ≤ radius b d :=
  by unfold radius;exact inv_anti₀ (by positivity) (by gcongr)

lemma rational_step {a b m d : ℕ} {β : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hm : β * d = m) (hl : β < a / (b:ℝ)) :
    2 * radius b d ≤ a / (b:ℝ) - β := by
  have hb' : 0 < (b:ℝ) := by positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hi : (m:ℝ) * b < (a:ℝ) * d := by
    rw [←hm,mul_right_comm]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hb').mp hl) hd'
  have hj : m*b + 1 ≤ a*d := Nat.succ_le_of_lt (by exact_mod_cast hi)
  have hk : (m:ℝ)*b + 1 ≤ (a:ℝ)*d := by exact_mod_cast hj
  rw [←hm] at hk
  unfold radius
  field_simp
  linarith

theorem snap {a b d : ℕ} {α β : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hg : ∃ m : ℕ, β * d = m) (hl : β ≤ α)
    (hu : α - β ≤ radius b d) (ha : α ≤ a / (b:ℝ))
    (hc : a / (b:ℝ) - α < radius b d) : β = α ∧ α = a / (b:ℝ) := by
  have he : β = a / (b:ℝ) := by
    obtain ⟨m,hm⟩ := hg
    apply (hl.trans ha).eq_or_lt.resolve_right
    intro ht
    linarith [rational_step hb hd hm ht]
  exact ⟨hl.antisymm (he ▸ ha),ha.antisymm (he ▸ hl)⟩

end CommutingGraph
