import SteinerMatching.LargeCuts
import SteinerMatching.Ratios
import SteinerMatching.First

/-! From cut statistics to a strict lower bound on the obstruction. -/
noncomputable section
open Finset
namespace SteinerMatching.Table
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)
variable (a : Table ι)
set_option maxHeartbeats 1000000

def rebate (i j : ι) := a.δ i j^2/a.x i j

lemma cross_one {s : Finset ι} (hs : 0 < a.z s) :
    4*cross s a.x - cross s a.rebate ≤ cross s a.g := by
  unfold cross
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    (a.edge i j).first_bound (hs.trans_le (price_ge a.nonneg hi hj))

lemma cross_coarse {s : Finset ι} (hs : 0 < a.z s) : 3*cross s a.x ≤ cross s a.g := by
  unfold cross
  simp only [mul_sum]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    (a.edge i j).coarse (hs.trans_le (price_ge a.nonneg hi hj))

lemma rebate_nonneg (s : Finset ι) : 0 ≤ cross s a.rebate :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (a.len i j)

lemma rebate_le (s : Finset ι) :
    cross s a.rebate ≤ (s.card:ℝ)*(k-s.card)*a.Z := by
  rw [← show (sᶜ.card:ℝ)=k-s.card by linarith [side_sum s],← cross_const]
  apply cross_mono
  intro i _ j _
  apply le_trans _ (price_le a.nonneg i j)
  have he := a.edge i j
  unfold rebate δ
  rcases (a.len i j).eq_or_lt with h|h
  · rw [← h,div_zero];exact he.price
  exact (div_le_iff₀ h).2 (by nlinarith [he.le_dist,he.price])

lemma g_symm (i j : ι) : a.g i j = a.g j i := by
  unfold g credit low high δ
  rw [a.symm i j,price_symm _ i j]
  ring

lemma g_total :
    (∑ s, a.z s*cross s a.g) ≤
      total (fun i j => (a.r i)⁻¹*(a.r j)⁻¹*
        (low (a.r i) (a.r j) (a.x i j)*high (a.r i) (a.r j) (a.x i j))) := by
  rw [← total_price a.z a.g_symm]
  apply total_mono
  intro i j
  rcases (a.edge i j).price.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (mul_nonneg (inv_pos.mpr (a.pos i)).le (inv_pos.mpr (a.pos j)).le)
      (mul_nonneg (a.edge i j).low_nonneg (a.edge i j).high_nonneg)
  unfold g credit δ
  rw [mul_div_cancel₀ _ h.ne']

lemma split_exists {T : ℝ} (hz : 0 < a.Z)
    (h : (∑ s, a.z s*cross s a.g) ≤ T*a.Z) :
    ∃ s, 0 < a.z s ∧ cross s a.g ≤ T := by
  by_contra! hn
  have hh : ∃ s, 0 < a.z s := by
    by_contra! hl
    exact (not_le_of_gt hz) (sum_nonpos fun s _ => hl s)
  obtain ⟨s, hs⟩ := hh
  apply (not_lt_of_ge h)
  unfold Z
  rw [mul_comm,sum_mul]
  refine sum_lt_sum ?_ ⟨s,mem_univ s,mul_lt_mul_of_pos_left (hn _ hs) hs⟩
  intro t _
  rcases (a.nonneg t).eq_or_lt with hh|hh
  · rw [← hh,zero_mul,zero_mul]
  exact (mul_lt_mul_of_pos_left (hn _ hh) hh).le

end SteinerMatching.Table
