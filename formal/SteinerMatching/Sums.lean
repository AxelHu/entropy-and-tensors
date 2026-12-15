import SteinerMatching.Pair
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! Finite symmetric sums and odd-cut prices. -/
noncomputable section
open Finset
namespace SteinerMatching
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 650000

def total (f : ι → ι → ℝ) := (∑ i, ∑ j, f i j)/2
def cross (s : Finset ι) (f : ι → ι → ℝ) := ∑ i ∈ s, ∑ j ∈ sᶜ, f i j
def inside (s : Finset ι) (f : ι → ι → ℝ) := (∑ i ∈ s, ∑ j ∈ s, f i j)/2
def sep (s : Finset ι) (i j : ι) : ℝ :=
  (if i ∈ s then if j ∈ s then 0 else 1 else if j ∈ s then 1 else 0)
def price (z : Finset ι → ℝ) (i j : ι) := ∑ s, z s * sep s i j

section
omit [Fintype ι]
lemma sep_nonneg (s : Finset ι) (i j : ι) : 0 ≤ sep s i j := by
  unfold sep; split_ifs <;> norm_num

lemma sep_le (s : Finset ι) (i j : ι) : sep s i j ≤ 1 := by
  unfold sep; split_ifs <;> norm_num

@[simp] lemma sep_refl (s : Finset ι) (i : ι) : sep s i i = 0 := by
  unfold sep; split_ifs <;> rfl

lemma sep_symm (s : Finset ι) (i j : ι) : sep s i j = sep s j i := by
  unfold sep; split_ifs <;> rfl

end
lemma price_symm (z : Finset ι → ℝ) (i j : ι) : price z i j = price z j i := by
  simp only [price, sep_symm _ i j]

@[simp] lemma price_refl (z : Finset ι → ℝ) (i : ι) : price z i i = 0 := by simp [price]

lemma price_le {z : Finset ι → ℝ} (hz : ∀ s, 0 ≤ z s) (i j : ι) : price z i j ≤ ∑ s, z s :=
  sum_le_sum fun s _ => mul_le_of_le_one_right (hz s) (sep_le s i j)

lemma price_ge {z : Finset ι → ℝ} (hz : ∀ s, 0 ≤ z s) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ sᶜ) : z s ≤ price z i j := by
  have h := single_le_sum (f := fun a => z a * sep a i j)
    (fun a _ => mul_nonneg (hz a) (sep_nonneg a i j)) (mem_univ s)
  simpa only [show sep s i j = 1 by simp [sep,hi,mem_compl.mp hj],mul_one] using h

omit [DecidableEq ι] in
lemma total_mono {f g : ι → ι → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    total f ≤ total g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j) (by norm_num)

lemma cross_mono {s : Finset ι} {f g : ι → ι → ℝ} (h : ∀ i ∈ s, ∀ j ∈ sᶜ, f i j ≤ g i j) :
    cross s f ≤ cross s g := sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj

lemma total_sep (s : Finset ι) {f : ι → ι → ℝ} (hf : ∀ i j, f i j = f j i) :
    total (fun i j => sep s i j*f i j) = cross s f := by
  let g := fun i j => if i ∈ s then if j ∈ sᶜ then f i j else 0 else 0
  have he : ∀ i j, sep s i j*f i j = g i j + g j i := by
    intro i j
    unfold sep g
    simp only [mem_compl]
    split_ifs <;> simp [hf]
  have hg : ∑ i, ∑ j, g i j = cross s f := by
    rw [← sum_add_sum_compl s]
    have hx : ∑ i ∈ sᶜ, ∑ j, g i j = 0 := by
      exact sum_eq_zero fun i hi => by simp [g,mem_compl.mp hi]
    rw [hx,add_zero]
    refine sum_congr rfl fun i hi => ?_
    simp only [g,if_pos hi,← sum_filter,filter_mem_eq_inter,univ_inter]
  have hg' : ∑ i, ∑ j, g j i = cross s f := by rw [sum_comm]; exact hg
  simp only [total, he, sum_add_distrib, hg,hg']
  ring

lemma total_price (z : Finset ι → ℝ) {f : ι → ι → ℝ} (hf : ∀ i j, f i j = f j i) :
    total (fun i j => price z i j*f i j) = ∑ s, z s*cross s f := by
  simp_rw [← total_sep _ hf]
  unfold total price
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),sum_mul]
  simp only [mul_assoc, div_mul_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),mul_sum,sum_mul]
  rw [sum_comm (s := univ (α := Finset ι))]
  exact sum_congr rfl fun _ _ => sum_comm

lemma total_split (s : Finset ι) {f : ι → ι → ℝ} (hf : ∀ i j, f i j = f j i) :
    total f = inside s f + inside sᶜ f + cross s f := by
  have hs : ∑ i ∈ sᶜ, ∑ j ∈ s, f i j = cross s f := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hf _ _
  have H : ∀ i, ∑ j, f i j = (∑ j ∈ s, f i j)+(∑ j ∈ sᶜ, f i j) :=
    fun i => (sum_add_sum_compl s (f i)).symm
  unfold total inside
  simp_rw [H]
  rw [← sum_add_sum_compl s, sum_add_distrib, sum_add_distrib (s:=sᶜ), hs]
  unfold cross
  ring

lemma cross_add (s : Finset ι) (f : ι → ℝ) :
    cross s (fun i j => f i+f j) = (sᶜ.card:ℝ)*(∑ i ∈ s, f i) + s.card*(∑ j ∈ sᶜ, f j) := by
  simp [cross, sum_add_distrib, ← mul_sum]

omit [DecidableEq ι] in
lemma sum_priced {z g : Finset ι → ℝ} {a : ℝ} (hz : ∀ s, 0 ≤ z s)
    (h : ∀ s, 0 < z s → a ≤ g s) : a*(∑ s, z s) ≤ ∑ s, z s*g s := by
  rw [mul_comm, sum_mul]
  refine sum_le_sum fun s _ => ?_
  rcases (hz s).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h s he) he.le

end SteinerMatching
