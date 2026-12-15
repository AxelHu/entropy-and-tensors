import SimilarityDimension.Rate

/-! Closure properties of sublinear costs. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Filter Topology
def Thin (f : ℕ → ℝ) := Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0)

variable {f g : ℕ → ℝ}

lemma Thin.const (x : ℝ) : Thin (fun _ => x) :=
  tendsto_const_div_atTop_nhds_zero_nat x

lemma Thin.add (hf : Thin f) (hg : Thin g) : Thin (fun n => f n + g n) := by
  unfold Thin at *
  simpa only [add_div,add_zero] using hf.add hg

lemma Thin.scale (hf : Thin f) (x : ℝ) : Thin (fun n => x * f n) := by
  unfold Thin at *
  simpa only [mul_div_assoc,mul_zero] using hf.const_mul x

lemma Thin.sandwich (hg : Thin g) (hf : ∀ n, 0 ≤ f n) (he : ∀ n, f n ≤ g n) :
    Thin f := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun n => div_nonneg (hf n) (Nat.cast_nonneg _)) ?_
  exact fun n => div_le_div_of_nonneg_right (he n) (Nat.cast_nonneg _)

lemma Thin.shift (hf : Thin f) (m : ℕ) : Thin (fun n => f (m+n)) := by
  unfold Thin at *
  have hh : Tendsto (fun n : ℕ => m+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id
  have h := hf.comp hh
  have ha := (tendsto_const_div_atTop_nhds_zero_nat (m:ℝ)).add_const 1
  have ht := h.mul ha
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change f (m+n) / (↑(m+n):ℝ) * ((m:ℝ)/n + 1) = _
  rw [Nat.cast_add]
  have : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

def errorAt (f : ℕ → ℝ) (x : ℝ) (n : ℕ) := n*x - f n

lemma thin_error {x : ℝ} (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 x)) :
    Thin (errorAt f x) := by
  have he := (tendsto_const_nhds (x:=x)).sub h
  rw [sub_self] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [errorAt,sub_div,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

end SimilarityDimension
