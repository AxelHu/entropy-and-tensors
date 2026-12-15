import SteinerMatching.Negative
import SteinerMatching.Table

/-! A numerical version of negative type for a bipartition. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [Nontrivial E]
local notation "k" => (Fintype.card ι : ℝ)

lemma Table.negative (a : Table ι) (x : ι → E) (hx : ∀ i j, a.x i j = dist (x i) (x j))
    (s : Finset ι) (ht : 0 < s.card) :
    (s.card:ℝ)*total a.x + (k-2*s.card)*k/s.card*inside s a.x ≤ k*cross s a.x := by
  let t := (s.card:ℝ)
  let n := (sᶜ.card:ℝ)
  let u := fun i => if i∈s then n else -t
  have h₁ i (hi : i∈s) : u i = n := if_pos hi
  have h₂ i (hi : i∈sᶜ) : u i = -t := if_neg (mem_compl.mp hi)
  have hu : ∑ i, u i = 0 := by
    rw [← sum_add_sum_compl s, sum_congr rfl h₁, sum_congr rfl h₂]
    simp only [sum_const,nsmul_eq_mul]
    unfold n t
    ring
  let f := fun i j => u i*u j*a.x i j
  have hn : total f ≤ 0 := by
    unfold f total
    simp_rw [hx]
    exact div_nonpos_of_nonpos_of_nonneg (negative_type u x hu) (by norm_num)
  have hsymm (i j) : f i j = f j i := by unfold f;rw [mul_comm (u i),a.symm i j]
  have hs : inside s f = n^2*inside s a.x := by
    unfold inside
    rw [← mul_div_assoc]
    simp only [mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [show f i j=u i*u j*a.x i j from rfl,h₁ i hi,h₁ j hj,pow_two]
  have hr : inside sᶜ f = t^2*inside sᶜ a.x := by
    unfold inside
    rw [← mul_div_assoc]
    simp only [mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [show f i j=u i*u j*a.x i j from rfl,h₂ i hi,h₂ j hj,pow_two,neg_mul_neg]
  have hc : cross s f = -(t*n)*cross s a.x := by
    unfold cross
    simp only [mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    unfold f
    rw [h₁ i hi,h₂ j hj]
    ring
  rw [total_split _ hsymm,hs,hr,hc] at hn
  rw [total_split s a.symm,← side_sum s]
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast ht
  field_simp
  unfold t n at hn
  linarith only [hn]

end SteinerMatching
