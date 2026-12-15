import SimilarityDimension.QuotientEntropy

/-! Clocks divisible by every fixed integer eventually, in any positive time proportion. -/
noncomputable section
namespace FixedSlices
open Filter Topology

def ticks (n : ℕ) : ℝ := n.factorial * (n:ℝ)
def runs (a : ℝ) (n : ℕ) := n.factorial * ⌊a * (n:ℝ)⌋₊

lemma ticks_pos {n : ℕ} (hn : 0 < n) : 0 < ticks n := by
  have := Nat.factorial_pos n
  unfold ticks
  positivity

theorem ticks_top : Tendsto ticks atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
  filter_upwards with n
  have he : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) he

theorem runs_top {a : ℝ} (ha : 0 < a) : Tendsto (runs a) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_nat_floor_mul_atTop a ha)
  filter_upwards with n
  exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.factorial_pos n)

theorem runs_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (runs a n : ℝ) / ticks n) atTop (𝓝 a) := by
  refine ((tendsto_nat_floor_mul_div_atTop ha.le).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
  filter_upwards with n
  rw [runs,ticks,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')];rfl

lemma runs_dvd (a : ℝ) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ n in atTop, m ∣ runs a n := by
  filter_upwards [eventually_ge_atTop m] with n hn
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial hm hn) _

lemma speed {f : ℕ → ℝ} {L a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L)) :
    Tendsto (fun n => f (runs a n) / ticks n) atTop (𝓝 (a*L)) := by
  refine ((runs_limit ha).mul (h.comp (runs_top ha))).congr' ?_
  filter_upwards [(runs_top ha).eventually (eventually_gt_atTop (0:ℕ))] with n hn
  simp only [Function.comp_apply]
  rw [div_mul_div_comm,mul_comm (ticks n),mul_div_mul_left _ _ (Nat.cast_pos.mpr hn).ne']

lemma fixed_cost (x : ℝ) : Tendsto (fun n => x / ticks n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ticks_top

end FixedSlices
