import OscillatingBox.Counts
import OscillatingBox.LogCost

/-! Box dimensions at all positive radii, not only on the dyadic lattice. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {E : Type*} [MetricSpace E] {K : Set E}

def profile (K : Set E) (δ : ℝ) : ℝ := Real.log (N K δ) / -Real.log δ
def lower (K : Set E) : ℝ := liminf (profile K) (𝓝[>] 0)
def upperBox (K : Set E) : ℝ := limsup (profile K) (𝓝[>] 0)

lemma log_s (n : ℕ) : -Real.log (s n) = n * Real.log 2 := by
  rw [s,Real.log_pow,one_div,Real.log_inv];ring

lemma choose_scale {x : ℝ} {N : ℕ} (hx : 0 < x) (h : x < s N) :
    ∃ k ≥ N, s (k+1) ≤ x ∧ x < s k := by
  have hh := crossed hx
  have hl := Nat.find_spec hh
  have hg : N < Nat.find hh := lt_of_not_ge fun h' => h.not_ge ((s_anti h').trans hl)
  have hp : Nat.find hh - 1 < Nat.find hh := by omega
  exact ⟨Nat.find hh - 1,by omega,by rw [Nat.sub_add_cancel (by omega)];exact hl,
    lt_of_not_ge (Nat.find_min hh hp)⟩

lemma log_N_nonneg (K : Set E) (x : ℝ) : 0 ≤ Real.log (N K x) := by
  by_cases h : N K x = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))

lemma profile_below (K : Set E) : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (profile K) := by
  refine isBoundedUnder_of_eventually_ge (a:=0) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
  have h := Real.log_neg (show 0 < x from hx) (show x < 1 from hx')
  exact div_nonneg (log_N_nonneg _ _) (neg_nonneg.mpr h.le)

lemma Regular.profile_above (h : Regular K) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (profile K) := by
  refine isBoundedUnder_of_eventually_le (a:=6) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (s_pos 1))]
    with x hx hx'
  have hx₀ : 0 < x := hx
  obtain ⟨k,hk,hl,hu⟩ := choose_scale hx₀ (show x < s 1 from hx')
  have h₁ : k * Real.log 2 ≤ -Real.log x := by
    rw [←log_s,neg_le_neg_iff]
    exact Real.log_le_log hx₀ hu.le
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : 0 < -Real.log x := lt_of_lt_of_le (mul_pos (by linarith) log_two) h₁
  have h₂ : (N K x:ℝ) ≤ (6:ℝ)^(k+1) := by
    exact_mod_cast (h.anti hl).trans (N_of_budget (h.six _))
  have h₃ : (1:ℝ) ≤ N K x := by exact_mod_cast (h.one_le k).trans (h.reverse hu.le hx₀)
  apply (div_le_iff₀ h₀).mpr
  refine (Real.log_le_log (by linarith) h₂).trans ?_
  rw [Real.log_pow]
  push_cast
  have h₄ := mul_le_mul_of_nonneg_left log_six (show 0 ≤ (k:ℝ)+1 by positivity)
  linarith [mul_le_mul_of_nonneg_right hk' log_two.le]

lemma dyadic_frequent {P : ℝ → Prop} (h : ∀ m : ℕ, ∃ k ≥ m, P (s k)) :
    ∃ᶠ δ in 𝓝[>] 0, P δ := by
  have hh : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨s_tendsto,Eventually.of_forall fun n => s_pos n⟩
  intro hn
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hh.eventually hn)
  obtain ⟨k,hk,hp⟩ := h m
  exact hm k hk hp

lemma profile_nonconvergent (K : Set E) (h : lower K < upperBox K) :
    ¬∃ d : ℝ, Tendsto (profile K) (𝓝[>] 0) (𝓝 d) := by
  rintro ⟨d,hd⟩
  exact h.ne (hd.liminf_eq.trans hd.limsup_eq.symm)

end OscillatingBox
