import DiagonalDimension.Word
import DiagonalOverlap.Refresh

/-! Independent letters tested by different bounded functions, with an explicit quadratic error. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

variable (μ : Law A)

lemma pair_factor (i j : Fin n) (hne : i ≠ j) (f g : A → ℝ) :
    mean (words μ n) (fun w => f (w i) * g (w j)) = mean μ f * mean μ g := by
  have hh := refresh_factor (fun _ : Fin n => μ) {j} (fun w => f (w i)) (fun w => g (w j))
    (fun w z => by simp [refresh,hne])
  refine hh.symm.trans ?_
  have he (x : W A n) : response (fun _ => μ) {j} (fun w => g (w j)) x = mean μ g := by
    simp only [response,refresh,mem_singleton,ite_true]
    exact maps_entry μ j g
  simp_rw [he]
  exact (mean_right (words μ n) _ _).trans (congrArg (· * mean μ g) (maps_entry μ i f))

def centered (f : A → ℝ) (x : A) := f x - mean μ f

def dev (f : Fin n → A → ℝ) (w : W A n) :=
  (∑ j, f j (w j)) - ∑ j, mean μ (f j)

def power (f : A → ℝ) := mean μ (fun x => (centered μ f x)^2)

lemma centered_zero (f : A → ℝ) : mean μ (centered μ f) = 0 := by
  unfold centered
  rw [mean_sub,mean_const,sub_self]

lemma dev_energy (f : Fin n → A → ℝ) :
    mean (words μ n) (fun w => (dev μ f w)^2) = ∑ j, power μ (f j) := by
  have hd (w : W A n) : dev μ f w = ∑ j, centered μ (f j) (w j) :=
    (sum_sub_distrib _ _).symm
  simp only [hd,sq,sum_mul,mul_sum,mean_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp only [power,sq]
    exact maps_entry μ i (fun x => centered μ (f i) x * centered μ (f i) x)
  · intro j _ he
    rw [pair_factor μ j i he,centered_zero,zero_mul]
  · simp

variable {K : Type*} [Fintype K]

theorem fluctuations (f : K → Fin n → A → ℝ) {C : ℝ}
    (h : ∀ i j, power μ (f i j) ≤ C) (b : ℝ) (hb : 0 ≤ b) :
    (words μ n).mass (univ.filter fun w => ∃ i, b < |dev μ (f i) w|) * b^2 ≤
    (Fintype.card K:ℝ) * (n*C) := by
  let p (w : W A n) := ∑ i, (dev μ (f i) w)^2
  have hh : mean (words μ n) p ≤ (Fintype.card K:ℝ) * (n*C) := by
    unfold p
    simp only [mean_sum,dev_energy]
    refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => h i j)).trans_eq ?_
    simp
  refine le_trans ?_ hh
  rw [mass,sum_mul]
  refine le_trans (sum_le_sum fun w hw => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
        mul_nonneg ((words μ n).nn x) (show 0 ≤ p x from sum_nonneg fun _ _ => sq_nonneg _)))
  obtain ⟨i,hi⟩ := (mem_filter.mp hw).2
  refine mul_le_mul_of_nonneg_left ?_ ((words μ n).nn w)
  exact (pow_le_pow_left₀ hb hi.le 2).trans ((sq_abs _).le.trans
      (single_le_sum (s:=univ) (f:=fun k => (dev μ (f k) w)^2) (fun _ _ => sq_nonneg _) (mem_univ i)))


end DiagonalDimension
