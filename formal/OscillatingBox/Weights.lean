import OscillatingBox.Pattern

/-! A geometric weight pays for the binary pattern and all C-labels. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def patterns : ℕ → Finset Pattern
  | 0 => {[]}
  | k+1 => ((patterns k).image (List.cons false)) ∪ ((patterns k).image (List.cons true))

lemma pattern_mem (w : Pattern) : w ∈ patterns w.length := by
  induction w with
  | nil => simp [patterns]
  | cons i w ih =>
    rw [List.length_cons,patterns]
    cases i
    · exact mem_union_left _ (mem_image_of_mem _ ih)
    · exact mem_union_right _ (mem_image_of_mem _ ih)

def wt (w : Pattern) : ℝ := (2:ℝ)^(q w) * (7/8:ℝ)^(b w)

lemma wt_nn (w : Pattern) : 0 ≤ wt w := by unfold wt; positivity

lemma wt_child (i : Bool) (w : Pattern) :
    wt (i::w) = ((2:ℝ)^i.toNat * (7/8:ℝ)^(byv i)) * wt w := by
  rw [wt,wt,b_cons,q_cons,pow_add,pow_add]; ring

lemma wt_image (k : ℕ) (i : Bool) :
    ∑ w ∈ (patterns k).image (List.cons i), wt w =
      ((2:ℝ)^i.toNat * (7/8:ℝ)^(byv i)) * ∑ w ∈ patterns k, wt w := by
  rw [sum_image,mul_sum]
  · apply sum_congr rfl
    exact fun w _ => wt_child _ _
  · intro x _ y _ he
    exact (List.cons.inj he).2

lemma wt_sum (k : ℕ) : ∑ w ∈ patterns k, wt w ≤ 1 := by
  induction k with
  | zero => simp [patterns,wt]
  | succ k ih =>
    rw [patterns,sum_union,wt_image,wt_image,←add_mul]
    · refine (mul_le_of_le_one_left (sum_nonneg (fun w _ => wt_nn w)) ?_).trans ih
      norm_num [byv]
    · rw [Finset.disjoint_left]
      rintro _ hx hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      obtain ⟨v,_,hv⟩ := mem_image.mp hy
      simp at hv

def chosen (n k : ℕ) := (patterns k).filter (good n)
def weight (w : Pattern) : ℕ := 2^(q w)
def mass (n : ℕ) : ℕ := ∑ k ∈ range (n+1), ∑ w ∈ chosen n k,weight w

lemma weight_le {n : ℕ} {w : Pattern} (h : good n w) :
    (weight w:ℝ) ≤ (8/7:ℝ)^(n+24) * wt w := by
  have hb : b w ≤ n+24 := (b_le_D w).trans h.2.1
  calc
    _ = (8/7:ℝ)^(b w) * wt w := by
      unfold weight wt
      push_cast
      rw [mul_left_comm,← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) (wt_nn w)

lemma mass_le (n : ℕ) : (mass n : ℝ) ≤ ((n:ℝ)+1) * (8/7:ℝ)^(n+24) := by
  unfold mass
  push_cast
  have h (k : ℕ) : (∑ w ∈ chosen n k,(weight w:ℝ)) ≤ (8/7:ℝ)^(n+24) := by
    calc
      _ ≤ ∑ w ∈ chosen n k, (8/7:ℝ)^(n+24) * wt w :=
        sum_le_sum fun w hw => weight_le (mem_filter.mp hw).2
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ (8/7:ℝ)^(n+24) := by
        apply mul_le_of_le_one_right (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun w _ _ => wt_nn w)).trans (wt_sum k)
  exact (sum_le_sum (s:=range (n+1)) fun k _ => h k).trans (by
    rw [sum_const,card_range,nsmul_eq_mul];push_cast;exact le_rfl)

end OscillatingBox
