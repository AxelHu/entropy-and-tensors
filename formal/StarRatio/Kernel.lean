import StarRatio.Cone
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Schur multipliers by pointwise elementary operations. -/
noncomputable section
namespace StarRatio
open Filter Topology Finset
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 900000

def Positive (f : ι → ι → ℝ) :=
  ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, a i*a j*f i j
def Schur (g : ι → ι → ℝ) :=
  ∀ f : ι → ι → ℝ, Positive f → Positive (fun i j => g i j*f i j)

variable {g h : ι → ι → ℝ}

lemma Positive.one : Positive (fun _ _ : ι => (1:ℝ)) := by
  intro a
  simp only [mul_one,← sum_mul_sum]
  exact mul_self_nonneg _

lemma Schur.positive (h : Schur g) : Positive g := by
  simpa using h _ Positive.one

lemma Schur.one : Schur (fun _ _ : ι => (1:ℝ)) := by
  intro f hf
  simpa using hf

lemma Schur.zero : Schur (fun _ _ : ι => (0:ℝ)) := by
  intro f hf a
  simp

lemma Schur.add (hg : Schur g) (hh : Schur h) :
    Schur (fun i j => g i j + h i j) := by
  intro f hf a
  simpa only [add_mul,mul_add,sum_add_distrib] using add_nonneg (hg _ hf a) (hh _ hf a)

lemma Schur.scale {c : ℝ} (hc : 0 ≤ c) (hg : Schur g) :
    Schur (fun i j => c*g i j) := by
  intro f hf a
  have he (i j) : a i*a j*(c*g i j*f i j)=c*(a i*a j*(g i j*f i j)) := by ring
  simp only [he,← mul_sum]
  exact mul_nonneg hc (hg f hf a)

lemma Schur.gram (a : ι → ℝ) : Schur (fun i j => a i*a j) := by
  intro f hf b
  have he (i j) : b i*b j*(a i*a j*f i j)=b i*a i*(b j*a j)*f i j := by ring
  simp only [he]
  exact hf (fun i => b i*a i)

lemma Schur.mul (hg : Schur g) (hh : Schur h) :
    Schur (fun i j => g i j*h i j) := by
  intro f hf
  simpa only [mul_assoc] using hg _ (hh f hf)

lemma Schur.pow (hg : Schur g) (n : ℕ) : Schur (fun i j => (g i j)^n) := by
  induction n with
  | zero => simpa using (Schur.one (ι:=ι))
  | succ n ih => simpa [pow_succ] using ih.mul hg

lemma Schur.limit {f : ℕ → ι → ι → ℝ} (hf : ∀ n, Schur (f n))
    (hl : ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (g i j))) : Schur g := by
  intro a ha b
  have ht := tendsto_finset_sum (univ : Finset ι) fun i _ =>
    tendsto_finset_sum (univ : Finset ι) fun j _ =>
      (tendsto_const_nhds (x:=b i*b j)).mul ((hl i j).mul_const (a i j))
  exact ge_of_tendsto ht (Eventually.of_forall fun n => hf n _ ha b)

lemma Cone.schur {f : ℝ → ℝ} (hf : Cone f) (hg : Schur g) :
    Schur (fun i j => f (g i j)) := by
  induction hf with
  | zero => exact Schur.zero
  | mon n => exact hg.pow (n+1)
  | add _ _ a b => exact a.add b
  | scale hc _ ih => exact ih.scale hc

lemma Schur.saving (hg : Schur g) (hb : ∀ i j, |g i j| ≤ 1) :
    Schur (fun i j => saving (g i j)) :=
  Schur.limit (fun n => (trunc_cone n).schur hg) (fun i j => trunc_limit (hb i j))

lemma Schur.series (hg : Schur g) (hb : ∀ i j, |g i j| < 1) :
    Schur (fun i j => (1-g i j)⁻¹) := by
  have h (n : ℕ) : Schur (fun i j => ∑ m ∈ range n, (g i j)^m) := by
    induction n with
    | zero => simpa using (Schur.zero (ι:=ι))
    | succ n ih => simpa only [sum_range_succ] using ih.add (hg.pow n)
  apply Schur.limit h
  intro i j
  exact (hasSum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs] using hb i j)).tendsto_sum_nat

end StarRatio
