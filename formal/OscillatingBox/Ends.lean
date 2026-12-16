import OscillatingBox.Subsequences

/-! The two small-dimension estimates and the planar lower bound at every scale. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {t : ℝ} {K : Set Plane} {L : Set Space}

lemma segment_lower (hf : Fixed (F t) K) (hb : K ⊆ box) (h0 : (0,0) ∈ K) :
    1 ≤ lower K := by
  have h : Regular K := ⟨hf.nonempty,plane_six hf hb⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro d hd
  obtain ⟨k,hk⟩ := exists_nat_gt (3/(1-d))
  apply le_liminf_of_le h.profile_above.isCoboundedUnder_ge
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (s_pos (k+2)))]
    with x hx hx'
  have hpos : 0 < x := hx
  obtain ⟨n,hn,hl,hu⟩ := choose_scale hpos (show x < s (k+2) from hx')
  have hu' : x < 1 := hu.trans_le (s_le_one _)
  have hn' : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hpos hu')
  rw [profile, le_div_iff₀ hn']
  by_cases hdd : d < 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hdd.le hn'.le).trans (log_N_nonneg _ _)
  have hr : 3 < ((n:ℝ)+1)*(1-d) := by
    rw [←div_lt_iff₀ (show 0 < 1-d by linarith)]
    exact hk.trans_le (by exact_mod_cast (show k ≤ n+1 by omega))
  have he : n-2+2 = n := by omega
  have h₁ := line_count hf h0 (n-2)
  rw [he] at h₁
  have h₂ : (1:ℝ) ≤ N K (s n) := by exact_mod_cast h.one_le n
  have h₃ : (N K (s n):ℝ) ≤ N K x := Nat.cast_le.mpr (h.reverse hu.le hpos)
  have h₄ : -Real.log x ≤ ((n:ℝ)+1) * Real.log 2 := by
    have ha := Real.log_le_log (s_pos _) hl
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,←log_s]
    exact neg_le_neg ha
  have h₅ : d*((n:ℝ)+1) ≤ ((n-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_left h₄ (le_of_not_gt hdd)).trans ?_
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h₅ log_two.le).trans
    ((h.log_at_least h₁).trans (Real.log_le_log (by linarith) h₃))

lemma plane_price (hf : Fixed (F θ) K) (hb : K ⊆ box) (j : ℕ) :
    Real.log (N K (s (exponent j ^ 2))) ≤
      (smallRate*(exponent j:ℝ)^2 + 33*exponent j) * Real.log 2 := by
  let r := exponent j
  have hr : 4 ≤ r := (approximants j).large
  have h : Regular K := ⟨hf.nonempty,plane_six hf hb⟩
  have h₁ : 0 < (N K (s (r^2)) : ℝ) :=
    Nat.cast_pos.mpr (h.one_le _)
  have h₂ : (N K (s (r^2)):ℝ) ≤ (mass (r^2):ℝ) * (cost (r^2) r:ℝ) := by
    exact_mod_cast N_of_budget (cheap hf hb (approximants j))
  unfold cost at h₂
  push_cast at h₂
  refine (Real.log_le_log h₁ (h₂.trans (price hr))).trans ((bound_log hr).trans ?_)
  apply mul_le_mul_of_nonneg_right _ log_two.le
  change smallRate*(r:ℝ)^2 + 32*r ≤ smallRate*(r:ℝ)^2 + 33*r
  linarith [Nat.cast_nonneg (α:=ℝ) r]

lemma space_price (hf : Fixed (G θ) L) (hb : L ⊆ cube) (j : ℕ) :
    Real.log (N L (s (exponent j ^ 2))) ≤
      ((smallRate+3/80)*(exponent j:ℝ)^2 + 33*exponent j) * Real.log 2 := by
  let r := exponent j
  have hr : 4 ≤ r := (approximants j).large
  have h : Regular L := ⟨hf.nonempty,space_six hf hb⟩
  have h₁ : 0 < (N L (s (r^2)) : ℝ) :=
    Nat.cast_pos.mpr (h.one_le _)
  have h₂ : (N L (s (r^2)):ℝ) ≤ (mass (r^2):ℝ) * (cost (r^2) r:ℝ) * 6^(r^2/80+1) := by
    exact_mod_cast N_of_budget (cheap_space hf hb (approximants j))
  unfold cost at h₂
  push_cast at h₂
  exact (Real.log_le_log h₁ (h₂.trans
    (mul_le_mul_of_nonneg_right (price hr) (by positivity)))).trans (bound_lift_log hr)

end OscillatingBox
