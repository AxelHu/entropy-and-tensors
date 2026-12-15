import SteinerMatching.Rebate
import SteinerMatching.Cuts

/-! Applying the centroid saving at a priced three-point side. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

variable [Fintype ι] [DecidableEq ι]

lemma price_triangle {z : Finset ι → ℝ} (hz : ∀ s, 0 ≤ z s) (i j l : ι) :
    price z i l ≤ price z i j + price z j l := by
  unfold price
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hz s)
  unfold sep
  split_ifs <;> norm_num

namespace Table
variable (a : Table ι)
def Tight (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a.x i j = a.r i+a.r j

lemma equal_price {s : Finset ι} (ht : a.Tight s) {i l : ι}
    (hi : i ∈ s) (hl : l ∈ s) (j : ι) : a.δ i j = a.δ l j := by
  by_cases e : i=l
  · rw [e]
  have hh := (a.edge i l).top
  unfold δ
  linarith only [hh,ht i hi l hl e,price_triangle a.nonneg i l j,
    price_triangle a.nonneg l i j,price_symm a.z i l]

omit [InnerProductSpace ℝ E] in
lemma center (x : ι → E) (hx : ∀ i j, a.x i j = dist (x i) (x j))
    {f : ℝ} (hf : ∀ q : E, f ≤ ∑ i, dist (x i) q) (s : Finset ι) :
    (s.card:ℝ)*f-2*inside s a.x ≤ cross s a.x := by
  have h := sum_le_sum (s:=s) fun i _ => hf (x i)
  have he (i : ι) : ∑ j, dist (x j) (x i) =
      (∑ j ∈ s, a.x i j) + (∑ j ∈ sᶜ, a.x i j) := by
    rw [sum_add_sum_compl]
    exact sum_congr rfl fun j _ => by rw [hx,dist_comm]
  simp only [he,sum_const,nsmul_eq_mul,sum_add_distrib] at h
  unfold inside cross
  linarith only [h]

lemma delta_distance {s : Finset ι} (ht : a.Tight s)
    {i l : ι} (hi : i ∈ s) (hl : l ∈ s) (hne : i ≠ l) (j : ι) :
    |a.x i j-a.x l j|+2*a.δ i j ≤ a.x i l := by
  rw [ht _ hi _ hl hne, ← le_sub_iff_add_le, abs_le]
  have eq := a.equal_price ht hi hl j
  unfold δ at *
  constructor
  · linarith only [eq,(a.edge l j).top,(a.edge i j).bottom,neg_le_abs (a.r i-a.r j)]
  · linarith only [eq,(a.edge i j).top,(a.edge l j).bottom,neg_le_abs (a.r l-a.r j)]

lemma triple_center (x : ι → E) (hx : ∀ i j, a.x i j = dist (x i) (x j))
    {f : ℝ} (hf : ∀ q : E, f ≤ ∑ i, dist (x i) q)
    {s : Finset ι} (hs : 0 < a.z s) (ht : s.card=3) (hc : a.Tight s) :
    3*f+2/3*cross s a.rebate-2*inside s a.x ≤ cross s a.x := by
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < s.card by omega)
  let m := (3:ℝ)⁻¹ • ∑ i ∈ s, x i
  have hdist (j : ι) : 3*dist (x j) m = ‖∑ i ∈ s, (x i-x j)‖ := by
    rw [dist_comm,dist_eq_norm, ← norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
      sum_sub_distrib,sum_const,ht,smul_sub]
    unfold m
    rw [smul_inv_smul₀ (by norm_num : (3:ℝ)≠0),← Nat.cast_smul_eq_nsmul ℝ 3 (x j),
      Nat.cast_ofNat]
  have h₁ (j : ι) (_ : j ∈ s) : 3 * dist (x j) m ≤ ∑ i ∈ s, a.x i j := by
    rw [hdist]
    simpa only [hx,dist_eq_norm] using norm_sum_le s (fun i => x i-x j)
  have h₂ (j : ι) (hj : j ∈ sᶜ) :
      3*dist (x j) m + 2/3*(∑ i ∈ s, a.rebate i j) ≤ ∑ i ∈ s, a.x i j := by
    have ht' : 0 < a.δ o j := hs.trans_le (price_ge a.nonneg ho hj)
    rw [hdist]
    have he i (hi : i ∈ s) : a.rebate i j = a.δ o j ^2/‖x i-x j‖ := by
      rw [rebate,a.equal_price hc hi ho j,hx,dist_eq_norm]
    rw [sum_congr rfl he]
    simp_rw [hx,dist_eq_norm]
    apply triple_saving _ ht _ _ ht'
    · intro i hi
      rw [← dist_eq_norm, ← hx, a.equal_price hc ho hi j]
      exact (a.edge i j).le_dist
    · intro i hi l hl hne
      rw [sub_sub_sub_cancel_right,← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
        ← hx,← hx,← hx,a.equal_price hc ho hi j]
      exact a.delta_distance hc hi hl hne _
  have h₃ := sum_le_sum h₁
  have h₄ := sum_le_sum h₂
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s:=sᶜ) (t:=s),
    sum_comm (s:=sᶜ) (t:=s)] at h₄
  rw [← mul_sum,sum_comm] at h₃
  have h₅ := hf m
  rw [← sum_add_sum_compl s] at h₅
  unfold inside cross
  linarith only [h₃,h₄,h₅]

end Table
end SteinerMatching
