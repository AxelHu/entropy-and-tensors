import FixedSlices.Achieve

/-! A direction may move with the block lengths. First fix a short test and only then pass to the subsequential limit. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {D : SIFS A E} {d : ℝ}
namespace Plan
variable (i : Plan D d) (V : Submodule ℝ E)

def test (m : ℕ) := (i.sys.proj V m - (cellFee E (finrank ℝ E + 2) + D.toll)) / m

lemma test_limit (h : D.Stable V) :
    Tendsto (i.test V) atTop (𝓝 (i.sys.down V ((i.stable V).mpr h)).s) := by
  have he := (i.sys.proj_limit V ((i.stable V).mpr h)).sub
    (tendsto_const_div_atTop_nhds_zero_nat (cellFee E (finrank ℝ E + 2) + D.toll))
  unfold test
  simpa only [sub_zero,sub_div] using he

lemma test_lower {W : ℕ → Submodule ℝ E} {φ : ℕ → ℕ}
    (h : Tendsto (fun n => shadow (W n)) atTop (𝓝 (shadow V)))
    (hs : ∀ n, D.Stable (W n)) (hφ : StrictMono φ) (a : ℝ) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ n in atTop,
      (runs a (φ n):ℝ) * i.test V m ≤ (i.p.multi (runs a (φ n))).read D (W n) := by
  filter_upwards [i.sys.local_proj h m,hφ.tendsto_atTop.eventually (runs_dvd a hm)] with n hn hd
  refine le_trans ?_ (i.p.divisible_lower D (W n) (hs n) hm hd)
  rw [test,i.p.read_multi D _ i.hp]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by change _ ≤ i.sys.proj _ _ - _; linarith) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

lemma cost_of_read (h : D.Stable V) :
    i.p.read D V - D.toll + finrank ℝ V * i.p.dur D ≤ i.sys.costV V * i.p.dur D := by
  rw [i.sys.costV_eq _ ((i.stable V).mpr h),i.p.dur_eq D i.hp,add_mul,
    div_mul_cancel₀ _ i.sys.chi_pos.ne',add_comm]
  exact add_le_add le_rfl (i.p.rate_lower D V i.hp h ((i.stable V).mpr h))

end Plan
end FixedSlices
