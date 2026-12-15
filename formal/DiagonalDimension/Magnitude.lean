import DiagonalDimension.Capacity

/-! Integer descriptions with a finite second moment, uniformly in the observation scale. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

lemma geometric_test (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (S : Finset ℕ) :
    (∑ j ∈ S, x ^ j) * (1-x) ≤ 1 := by
  let N := S.sup id + 1
  have h : S ⊆ range N := fun j hj => mem_range.mpr <|
    Nat.lt_succ_of_le (le_sup (f:=id) hj)
  refine (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg h (f:=fun j => x ^ j) (fun _ _ _ => by positivity))
    (sub_nonneg.mpr hx'.le)).trans ?_
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

theorem unary (μ : Law Ω) (f : Ω → ℕ) :
    μ.H f ≤ (mean μ (fun x => (f x:ℝ)) + 1) * Real.log 2 := by
  let w (n : ℕ) := (2:ℝ)⁻¹ ^ (n+1)
  let S := @image Ω ℕ (fun a b => Classical.propDecidable (a=b)) f univ
  have hw : (∑ n ∈ S, w n) ≤ 1 := by
    have h := geometric_test (2:ℝ)⁻¹ (by norm_num) (by norm_num) S
    simp only [w,pow_succ,←sum_mul]
    linarith
  refine (kraft μ f w (fun _ => by unfold w;positivity)
    (fun _ _ => by unfold w;positivity) hw).trans_eq ?_
  simp only [w,Real.log_pow,Real.log_inv,mul_neg,neg_neg,Nat.cast_add,Nat.cast_one,
    mean_right,mean_add,mean_const]

def mag (q : ℕ) (z : ℝ) := ⌊|z|/(q:ℝ)⌋₊

lemma mag_diff {q : ℕ} (hq : 0 < q) {x y : ℝ} (h : mag q x = mag q y)
    (e : decide (0 ≤ x) = decide (0 ≤ y)) : |x-y| ≤ (q:ℝ) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha (z : ℝ) : (mag q z:ℝ)*q ≤ |z| ∧ |z| < ((mag q z:ℝ)+1)*q :=
    ⟨(le_div_iff₀ hq').mp <| Nat.floor_le (by positivity),
      (div_lt_iff₀ hq').mp (Nat.lt_floor_add_one _)⟩
  have hh := ha x
  rw [h] at hh
  have he := ha y
  have hd : (0 ≤ x ↔ 0 ≤ y) := by simpa using e
  rw [abs_le]
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg (hd.mpr hy)] at hh
    rw [abs_of_nonneg hy] at he
    constructor <;> linarith
  · rw [abs_of_neg (lt_of_not_ge (mt hd.mp hy))] at hh
    rw [abs_of_neg (lt_of_not_ge hy)] at he
    constructor <;> linarith

variable (μ : Law Ω) (f : Ω → ℝ)

lemma mag_price {q : ℕ} (hq : 0 < q) (c : ℝ) :
    μ.H (fun x => ⌊f x⌋) ≤
      μ.H (fun x => mag q (f x - c)) + Real.log 2 + Real.log (3*q) := by
  let m (x : Ω) := mag q (f x - c)
  let b (x : Ω) := decide (0 ≤ f x - c)
  have hb : μ.H b ≤ Real.log 2 := by simpa using μ.H_bound b
  refine le_trans (H_from μ (finer m b) _ ?_) (add_le_add_left
    ((H_pair_le μ m b).trans (add_le_add_right hb _)) (Real.log (3*q)))
  refine CE_cover _ _ _ (by positivity) fun x _ =>
    ⟨Icc (⌊f x⌋ - q) (⌊f x⌋ + q),?_,fun y _ e => ?_⟩
  · rw [Int.card_Icc]
    norm_cast
    omega
  · have h := mag_diff (x:=f y - c) (y:=f x - c) hq (Prod.mk.inj e).1 (Prod.mk.inj e).2
    rw [sub_sub_sub_cancel_right] at h
    have hy := floor_near (abs_le.mp h).2
    have hx := floor_near (x:=f x) (y:=f y) (n:=q) (by linarith [(abs_le.mp h).1])
    exact mem_Icc.mpr ⟨by omega,hy⟩

def spread := mean (indep μ μ) (fun p => (f p.1 - f p.2)^2)

lemma spread_nn : 0 ≤ spread μ f := mean_nn _ fun _ => sq_nonneg _

def penalty (c : ℝ) := (c + 2) * Real.log 2 + Real.log 2 + Real.log 3

lemma penalty_nn {c : ℝ} (hc : 0 ≤ c) : 0 ≤ penalty c := by
  unfold penalty
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
    (Real.log_nonneg (by norm_num))) (Real.log_nonneg (by norm_num))

lemma mag_price_sq {q : ℕ} (hq : 0 < q) (c : ℝ) :
    μ.H (fun x => ⌊f x⌋) ≤ Real.log q +
      penalty (mean μ (fun x => (f x - c)^2) / (q:ℝ)^2) := by
  refine (mag_price μ f hq c).trans ?_
  have he := unary μ (fun x => mag q (f x-c))
  have hb : mean μ (fun x => (mag q (f x-c):ℝ)) ≤
      mean μ (fun x => (f x - c)^2) / (q:ℝ)^2 + 1 := by
    rw [←mean_div,←mean_const μ 1,←mean_add]
    refine mean_mono _ fun x => (Nat.floor_le (by positivity)).trans ?_
    have h := sq_nonneg (|f x - c| / (q:ℝ) - 1)
    rw [←sq_abs (f x-c),←div_pow]
    nlinarith [sq_nonneg (|f x - c| / (q:ℝ))]
  have ht := mul_le_mul_of_nonneg_right hb (Real.log_nonneg (x:=2) (by norm_num))
  rw [Real.log_mul (by norm_num) (by positivity)]
  unfold penalty
  linarith

theorem price_spread {q : ℕ} (hq : 0 < q) {R : ℝ} (hv : spread μ f ≤ R * (q:ℝ)^2) :
    μ.H (fun x => ⌊f x⌋) ≤ Real.log q + penalty R := by
  have h := mean_mono μ fun y => mag_price_sq μ f hq (f y)
  simp only [penalty,mean_const,mean_add,mean_right,mean_div] at h
  rw [spread,mean_indep μ μ (fun x y => (f x - f y)^2),mean_mul] at hv
  have hh := (div_le_iff₀ (show 0 < (q:ℝ)^2 by positivity)).mpr hv
  unfold penalty
  linarith [mul_le_mul_of_nonneg_right hh (Real.log_nonneg (x:=2) (by norm_num))]

end DiagonalDimension
