import PeakPressure.Stop

/-! A separated set in a narrow column is counted by its vertical grid; the constants are explicit. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def separated (P : Finset (ℝ × ℝ)) (n : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, |p.1-q.1| ≤ dy (-n) → |p.2-q.2| ≤ dy (-n) → p = q

theorem grid_sep (n x y : ℝ) (h : |dy n * (x-y)| ≤ 1) : |x-y| ≤ dy (-n) := by
  rw [abs_mul, abs_of_pos (dy_pos n)] at h
  exact (mul_le_mul_iff_right₀ (dy_pos n)).mp (by
    rw [dy_scale, add_neg_cancel, dy_zero]
    exact h)

theorem count_column {P : Finset (ℝ × ℝ)} {n H : ℝ}
    (hp : separated P n) (hn : 0 ≤ H)
    (h : ∀ p ∈ P, ∀ q ∈ P, |p.1-q.1| ≤ dy (-n) ∧ dy n * |p.2-q.2| ≤ H) :
    (P.card : ℝ) ≤ H + 1 := by
  by_cases he : P.Nonempty
  · obtain ⟨p₀,hm,hmin⟩ := exists_min_image P Prod.snd he
    let f := fun p : ℝ × ℝ => dy n * (p.2-p₀.2)
    have hpos : ∀ p ∈ P, 0 ≤ f p := fun p hq =>
      mul_nonneg (dy_pos n).le (sub_nonneg.mpr (hmin p hq))
    have hc : P.card ≤ (range (⌊H⌋₊ + 1)).card := by
      apply card_le_card_of_injOn (fun p => ⌊f p⌋₊)
      · intro p hv
        refine mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono ?_))
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (dy_pos n).le).trans (h p hv _ hm).2
      · intro p hv q hw heq
        refine hp p hv q hw (h p hv q hw).1 (grid_sep _ _ _ ?_)
        have p1 := Nat.floor_le (hpos p hv)
        have q1 := Nat.floor_le (hpos q hw)
        have p2 := Nat.lt_floor_add_one (f p)
        have q2 := Nat.lt_floor_add_one (f q)
        change ⌊f p⌋₊ = ⌊f q⌋₊ at heq
        rw [heq] at p1 p2
        rw [show dy n * (p.2-q.2) = f p - f q by unfold f; ring]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [card_range] at hc
    have hn' := Nat.floor_le hn
    exact (Nat.cast_le.mpr hc).trans (by push_cast; linarith)
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    exact by linarith

theorem count_cover {α β : Type*} {P : Finset α} {F : Finset β}
    {g : β → Finset α} (f : β → ℝ)
    (hp : ∀ p ∈ P, ∃ x ∈ F, p ∈ g x)
    (hg : ∀ x ∈ F, ((g x).card : ℝ) ≤ f x) :
    (P.card : ℝ) ≤ ∑ x ∈ F, f x := by
  classical
  have h : P ⊆ F.biUnion g := fun p h => mem_biUnion.mpr (hp p h)
  have h1 := (card_le_card h).trans card_biUnion_le
  exact (Nat.cast_le.mpr h1).trans (by rw [Nat.cast_sum]; exact sum_le_sum hg)

end PeakPressure
