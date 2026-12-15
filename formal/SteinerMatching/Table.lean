import SteinerMatching.Cost

/-! The normalized numerical data of a dual certificate. -/
noncomputable section
open Finset
namespace SteinerMatching
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

def off (f : ι → ι → ℝ) (i j : ι) := if i=j then 0 else f i j

lemma total_off (f : ι → ι → ℝ) :
    total (off f) = total f-(∑ i, f i i)/2 := by
  have he (i j : ι) : off f i j = f i j - (if j=i then f i i else 0) := by
    by_cases h : i=j
    · subst j; simp [off]
    · simp [off,h,Ne.symm h]
  simp only [total,he,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,sub_div]

lemma off_radii {r : ι → ℝ} (hR : ∑ i, r i = 1) :
    total (off fun i j => r i+r j) = k-1 := by
  rw [total_off]
  simp only [total,sum_add_distrib,sum_const,hR,nsmul_eq_mul,← mul_sum,card_univ]
  ring

lemma off_high {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : ∑ i, r i = 1) :
    total (off fun i j => (r i)⁻¹*(r j)⁻¹*(r i+r j)^2) =
      (∑ i, (r i)⁻¹) + k*(k-2) := by
  have hh (i j : ι) : (r i)⁻¹*(r j)⁻¹*(r i+r j)^2 =
      (r i)⁻¹*r j+(r j)⁻¹*r i+2 := by
    have hi := hr i
    have hj := hr j
    field_simp
    ring
  rw [total_off]
  simp only [total,hh,sum_add_distrib,sum_const,hR,nsmul_eq_mul,← mul_sum,← sum_mul,
    card_univ,inv_mul_cancel₀ (hr _).ne']
  ring

omit [DecidableEq ι] in
lemma total_add (f g : ι → ι → ℝ) :
    total (fun i j => f i j+g i j) = total f+total g := by
  simp only [total,sum_add_distrib,add_div]

omit [DecidableEq ι] in
lemma total_sub (f g : ι → ι → ℝ) :
    total (fun i j => f i j-g i j) = total f-total g := by
  simp only [total,sum_sub_distrib,sub_div]

omit [DecidableEq ι] in
lemma total_mul (a : ℝ) (f : ι → ι → ℝ) :
    total (fun i j => a*f i j) = a*total f := by
  simp only [total,← mul_sum,mul_div_assoc]

structure Table (ι : Type*) [Fintype ι] [DecidableEq ι] where
  r : ι → ℝ
  z : Finset ι → ℝ
  x : ι → ι → ℝ
  norm : ∑ i, r i = 1
  nonneg : ∀ s, 0 ≤ z s
  sides : ∀ s, 0 < z s → 3 ≤ s.card ∧ 3 ≤ sᶜ.card
  edge : ∀ i j, Edge (r i) (r j) (x i j) (price z i j)
  symm : ∀ i j, x i j = x j i
  refl : ∀ i, x i i = 0

namespace Table
variable (a : Table ι)
def W := ∑ i, (a.r i)⁻¹
def Z := ∑ s, a.z s
def δ := price a.z
def g (i j : ι) := credit (a.r i) (a.r j) (a.x i j) (a.δ i j)
def variance := total (fun i j => (a.r i)⁻¹*(a.r j)⁻¹*a.x i j^2)
def defect := total (off fun i j => loss (a.r i) (a.r j) (a.x i j))

lemma Z_nonneg : 0 ≤ a.Z := sum_nonneg fun s _ => a.nonneg s
lemma pos (i) : 0 < a.r i := (a.edge i i).left
lemma W_lower : k^2 ≤ a.W := spread a.pos a.norm
lemma len (i j) : 0 ≤ a.x i j := (a.edge i j).price.trans (a.edge i j).le_dist

lemma cap : 2*tri k*a.Z ≤ k-1 := by
  have hc : total (fun i j => 2*price a.z i j) ≤ total (off fun i j => a.r i+a.r j) := by
    apply total_mono
    intro i j
    by_cases h : i=j
    · subst j; simp [off]
    simp only [off, if_neg h]
    linarith only [(a.edge i j).le_left,(a.edge i j).le_right]
  rw [total_mul, off_radii a.norm] at hc
  unfold Z
  linarith only [price_floor a.nonneg a.sides,hc]

lemma cap_small (hk : 6 ≤ k) : a.Z ≤ 5/18 := by
  have hc := a.cap
  unfold tri at hc
  apply le_of_mul_le_mul_left _ (show 0 < k-3 by linarith)
  linarith only [hk,hc]

lemma upper : total a.x ≤ k-1-tri k*a.Z := by
  have hc : total (fun i j => a.x i j+price a.z i j) ≤ total (off fun i j => a.r i+a.r j) := by
    apply total_mono
    intro i j
    by_cases h : i=j
    · subst j; simp [off,a.refl]
    simp only [off, if_neg h]
    linarith only [(a.edge i j).top]
  rw [total_add,off_radii a.norm] at hc
  unfold Z
  linarith only [price_floor a.nonneg a.sides,hc]

lemma first_id : a.variance + a.defect = a.W + k*(k-2) := by
  unfold variance defect W
  rw [← total_add, ← off_high a.pos a.norm]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j; simp [off,a.refl]
  simp only [off,if_neg h,loss,high]
  ring

end Table
end SteinerMatching
