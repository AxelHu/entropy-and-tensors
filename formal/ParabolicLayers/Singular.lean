import ParabolicLayers.Rates

/-! Euclidean singular-value growth for all schedules of words. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

def singularSet (w : List Digit) : Set ℝ :=
  {r | ∃ p : Plane, length₂ p = 1 ∧ r = length₂ (w.foldr lin p)}

lemma scale_limits (w : List Digit) :
    (1 / 2^w.length ≤ sSup (singularSet w) ∧ sSup (singularSet w) ≤ 4 / 2^w.length) ∧
    ((1/4) / 4^w.length ≤ sInf (singularSet w) ∧ sInf (singularSet w) ≤ 1 / 4^w.length) := by
  have hv : length₂ (w.foldr lin (0,1)) = 1 / 4^w.length := by
    rw [length₂,horizontal,vertical _ _ rfl]
    dsimp
    rw [zero_div,zero_pow (by norm_num : 2 ≠ 0),zero_add,Real.sqrt_sq (by positivity)]
  have e₂ : 1/4^w.length ∈ singularSet w :=
    ⟨(0,1),by norm_num [length₂],hv.symm⟩
  have e₁ : length₂ (w.foldr lin (1,0)) ∈ singularSet w :=
    ⟨(1,0),by norm_num [length₂],rfl⟩
  have hl : ∀ r ∈ singularSet w, (1/4)/4^w.length ≤ r := by
    rintro _ ⟨p,hp,rfl⟩
    have hh := inverse_bound w p
    rw [hp] at hh
    rw [div_right_comm]
    linarith
  have hh : ∀ r ∈ singularSet w, r ≤ 4/2^w.length := by
    rintro _ ⟨p,hp,rfl⟩
    refine (length₂_bounds _ _).2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [length₂_first p,length₂_second p]
  refine ⟨⟨?_,csSup_le ⟨_,e₁⟩ hh⟩,le_csInf ⟨_,e₂⟩ hl,csInf_le ⟨_,hl⟩ e₂⟩
  refine le_trans ?_ (le_csSup ⟨_,hh⟩ e₁)
  simpa only [abs_one] using (length₂_bounds w (1,0)).1

lemma log_limit {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.log (c/a^n)/n) atTop (𝓝 (-Real.log a)) := by
  have hh := (tendsto_natCast_atTop_atTop.const_div_atTop (Real.log c)).sub_const (Real.log a)
  rw [zero_sub] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht : (n:ℝ) ≠ 0 := by positivity
  rw [Real.log_div hc.ne' (by positivity),Real.log_pow]
  field_simp

lemma squeeze_rate {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    {s : ℕ → ℝ} (hs : ∀ n : ℕ, c/a^n ≤ s n ∧ s n ≤ d/a^n) :
    Tendsto (fun n : ℕ => Real.log (s n)/n) atTop (𝓝 (-Real.log a)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (log_limit ha hc) (log_limit ha hd) ?_ ?_
  · intro n
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (hs n).1) (by positivity)
  · intro n
    have hp : 0 < s n := (by positivity : 0 < c/a^n).trans_le (hs n).1
    exact div_le_div_of_nonneg_right (Real.log_le_log hp (hs n).2) (by positivity)

theorem exponents (w : ℕ → List Digit) (hw : ∀ n, (w n).length = n) :
    Tendsto (fun n : ℕ => Real.log (sSup (singularSet (w n))) / n) atTop (𝓝 (-Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (sInf (singularSet (w n))) / n) atTop (𝓝 (-Real.log 4)) ∧
    ∀ n, (w n).foldr lin (0,1) = (0,1/4^n) := by
  refine ⟨squeeze_rate (c:=1) (d:=4) (by norm_num) (by norm_num) (by norm_num) ?_,
    squeeze_rate (c:=1/4) (d:=1) (by norm_num) (by norm_num) (by norm_num) ?_,?_⟩
  · intro n
    simpa only [hw] using (scale_limits (w n)).1
  · intro n
    simpa only [hw] using (scale_limits (w n)).2
  intro n
  apply Prod.ext
  · rw [horizontal]
    simp
  · rw [vertical _ _ rfl,hw]

end ParabolicLayers
