import PeakPressure.Formula

/-! Smooth the maximal cut by a sum over all cuts. This prevents a logarithm per shear term. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def cuts (f : List ι → List ι → ℝ) : List ι → ℝ
| [] => f [] []
| i::w => f [] (i::w) + cuts (fun v z => f (i::v) z) w

variable {f g : List ι → List ι → ℝ} {w : List ι}

theorem cuts_cons (f : List ι → List ι → ℝ) (i : ι) (w : List ι) :
    cuts f (i::w) = f [] (i::w) + cuts (fun v z => f (i::v) z) w := by rw [cuts]

theorem cuts_le (h : ∀ v z, w = v++z → f v z ≤ g v z) :
    cuts f w ≤ cuts g w := by
  induction w generalizing f g with
  | nil => rw [cuts,cuts];exact h [] [] rfl
  | cons i w ih =>
    rw [cuts_cons,cuts_cons]
    exact add_le_add (h [] _ rfl) (ih fun v z e => h (i::v) z (by simp [e]))

theorem cuts_eq (h : ∀ v z, w = v++z → f v z = g v z) :
    cuts f w = cuts g w :=
  le_antisymm (cuts_le fun v z e => (h v z e).le) (cuts_le fun v z e => (h v z e).ge)

theorem cuts_mul (c : ℝ) (f : List ι → List ι → ℝ) (w : List ι) :
    c * cuts f w = cuts (fun v z => c * f v z) w := by
  induction w generalizing f with
  | nil => simp [cuts]
  | cons i w ih => rw [cuts_cons,cuts_cons,mul_add,ih]

theorem cuts_nn (hf : ∀ v z, 0 ≤ f v z) (w : List ι) : 0 ≤ cuts f w := by
  induction w generalizing f with
  | nil => rw [cuts];exact hf _ _
  | cons i w ih =>
    rw [cuts_cons]
    exact add_nonneg (hf _ _) (ih fun v z => hf (i::v) z)

theorem cut_le (hf : ∀ v z, 0 ≤ f v z) (v z : List ι) : f v z ≤ cuts f (v++z) := by
  induction v generalizing f with
  | nil =>
    cases z with
    | nil => simp [cuts]
    | cons i z =>
      rw [List.nil_append,cuts_cons]
      exact le_add_of_nonneg_right (cuts_nn (fun v t => hf (i::v) t) z)
  | cons i w ih =>
    rw [List.cons_append,cuts_cons]
    exact (ih (f:=fun v z => f (i::v) z) (fun v t => hf (i::v) t)).trans
      (le_add_of_nonneg_left (hf _ _))

theorem cuts_sum [Fintype ι] [DecidableEq ι] (hf : ∀ v z, 0 ≤ f v z) (k : ℕ) :
    ∑ w ∈ words ι k, cuts f w ≤ ∑ v ∈ words ι k, ∑ z ∈ words ι k, f v z := by
  induction k generalizing f with
  | zero => simp [words,cuts]
  | succ k ih =>
    rw [sum_words, sum_words (fun v => ∑ z ∈ words ι (k+1), f v z),
      sum_words (f []), show cuts f [] = f [] [] by rw [cuts]]
    simp only [cuts_cons,sum_add_distrib]
    rw [← add_assoc]
    apply add_le_add le_rfl
    refine sum_le_sum fun i _ => (ih (f:=fun v z => f (i::v) z)
      (fun v z => hf _ _)).trans ?_
    exact sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg
      (fun z h => mem_words.mpr (Nat.le_succ_of_le (mem_words.mp h))) (fun _ _ _ => hf _ _)

end PeakPressure
