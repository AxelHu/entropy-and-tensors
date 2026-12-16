import TriangleClouds.Cover

/-! An upper box estimate at arbitrary radii, with the limsup definition. -/
noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def profile (K : Set Space) (r : ℝ) : ℝ := Real.log (N K r) / -Real.log r

def upperBox (K : Set Space) : ℝ := limsup (profile K) (𝓝[>] 0)

def similarityValue (t : ℝ) := Real.log 3 / -Real.log t

variable {K : Set Space} {t r : ℝ}

lemma profile_below (K : Set Space) : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (profile K) := by
  refine isBoundedUnder_of_eventually_ge (a:=0) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
  have h := Real.log_neg (show 0 < x from hx) (show x < 1 from hx')
  apply div_nonneg _ (neg_nonneg.mpr h.le)
  by_cases he : N K x = 0
  · simp [he]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)

lemma profile_upper (h : 0 < t) (h' : t < 1)
    (hf : Fixed (F t) K) (hb : K ⊆ closedBall 0 1)
    (hr : 0 < r) (hr' : r < 1) :
    Real.log (N K r) ≤ similarityValue t * -Real.log r + Real.log 3 := by
  have hs := crossed h h' hr
  have hu := Nat.find_spec hs
  have hp : 0 < Nat.find hs := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,pow_zero] at hu
    exact hr'.not_ge hu
  let n := Nat.find hs - 1
  have hl : r < t^n := lt_of_not_ge (Nat.find_min hs (show n < Nat.find hs by
    unfold n;omega))
  have hc : externalCoveringNumber r.toNNReal K ≤ ((3^(n+1):ℕ):ℕ∞) :=
    upper_count h hf hb (by rw [show n+1=Nat.find hs by unfold n;omega];exact hu)
  have hu' : (N K r:ℝ) ≤ (3:ℝ)^(n+1) := by
    have h₁ : N K r ≤ 3^(n+1) := by simpa [N] using ENat.toNat_le_toNat hc (ENat.coe_ne_top _)
    exact_mod_cast h₁
  have h₀ : (0:ℝ) < N K r := by
    have hp' := (externalCoveringNumber_pos_iff (ε:=r.toNNReal)).mpr hf.nonempty
    have h₁ : (0:ℕ∞) < ↑(N K r) := by
      rw [N,ENat.coe_toNat (finite_cover h h' hf hb hr)]
      exact hp'
    exact_mod_cast h₁
  refine (Real.log_le_log h₀ hu').trans ?_
  rw [Real.log_pow]
  push_cast
  have hh := Real.log_le_log hr hl.le
  rw [Real.log_pow] at hh
  have h₁ : 0 < -Real.log t := neg_pos.mpr (Real.log_neg h h')
  have h₂ : (n:ℝ)* -Real.log t ≤ -Real.log r := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ similarityValue t from
    div_nonneg (Real.log_nonneg (by norm_num)) h₁.le)
  rw [mul_comm (n:ℝ),← mul_assoc,similarityValue,div_mul_cancel₀ _ h₁.ne'] at h₃
  unfold similarityValue
  linarith

lemma box_bound (h : 0 < t) (h' : t < 1)
    (hf : Fixed (F t) K) (hb : K ⊆ closedBall 0 1) :
    upperBox K ≤ similarityValue t := by
  apply le_of_forall_pos_le_add
  intro ε he
  apply limsup_le_of_le (profile_below K).isCoboundedUnder_le
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (Real.exp_pos (-Real.log 3 / ε))),mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr' h₁
  have hp := show 0 < r from hr
  have hh := show r < 1 from h₁
  have he' := (lt_div_iff₀ he).mp ((Real.log_lt_iff_lt_exp hp).mpr hr')
  exact (div_le_iff₀ (neg_pos.mpr (Real.log_neg hp hh))).mpr (by
    linarith [profile_upper h h' hf hb hp hh])

end TriangleClouds
