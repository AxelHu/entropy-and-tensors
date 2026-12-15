import SteinerMatching.Weights

/-! Global identities for reciprocal weights and the gains charged to each split. -/
noncomputable section
open Finset
namespace SteinerMatching
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 900000

lemma extra_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 ≤ extra r s := by
  unfold extra
  field_simp
  nlinarith [sq_nonneg (r-s)]

lemma extra_sum {r : ι → ℝ} (hR : ∑ i, r i = 1) :
    total (fun i j => extra (r i) (r j)) = (∑ i, (r i)⁻¹) - (Fintype.card ι:ℝ)^2 := by
  simp only [total, extra, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    hR, mul_one, sum_const, card_univ, nsmul_eq_mul]
  ring

variable [DecidableEq ι]
lemma cross_le_total (s : Finset ι) {f : ι → ι → ℝ} (hf : ∀ i j, f i j = f j i)
    (hp : ∀ i j, 0 ≤ f i j) : cross s f ≤ total f := by
  rw [← total_sep s hf]
  exact total_mono fun i j => mul_le_of_le_one_left (hp i j) (sep_le s i j)

lemma cross_const (s : Finset ι) (a : ℝ) :
    cross s (fun _ _ => a) = s.card*(sᶜ.card:ℝ)*a := by
  simp [cross,mul_assoc]

lemma cross_prod (s : Finset ι) {p : ι → ℝ} :
    cross s (fun i j => p i*p j) ≤ (∑ i, p i)^2/4 := by
  unfold cross
  rw [← sum_mul_sum,← sum_add_sum_compl s]
  nlinarith [sq_nonneg ((∑ i ∈ s, p i)-(∑ i ∈ sᶜ, p i))]

lemma cross_card (s : Finset ι) (ht : 3 ≤ s.card) (hn : 3 ≤ sᶜ.card) :
    tri (Fintype.card ι) ≤ (s.card:ℝ)*sᶜ.card := by
  unfold tri
  have hx : 3 ≤ (s.card:ℝ) := by exact_mod_cast ht
  have hy : 3 ≤ (sᶜ.card:ℝ) := by exact_mod_cast hn
  nlinarith [side_sum s]

lemma cross_lower (w : ι → ℝ) (s : Finset ι) (ht : 3 ≤ s.card) (hn : 3 ≤ sᶜ.card)
    {b : ℝ} (hb : ∀ a : Finset ι, 3 ≤ a.card → b ≤ ∑ i ∈ a, w i) :
    3*(∑ i, w i)+((Fintype.card ι:ℝ)-6)*b ≤ cross s (fun i j => w i+w j) := by
  rw [cross_add, ← sum_add_sum_compl s, ← side_sum s]
  have hx : 3 ≤ (s.card:ℝ) := by exact_mod_cast ht
  have hy : 3 ≤ (sᶜ.card:ℝ) := by exact_mod_cast hn
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hb _ hn)),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (hb _ ht))]

lemma price_floor {z : Finset ι → ℝ}
    (hz : ∀ u, 0 ≤ z u) (hs : ∀ u, 0 < z u → 3 ≤ u.card ∧ 3 ≤ uᶜ.card) :
    tri (Fintype.card ι)*(∑ s, z s) ≤ total (price z) := by
  have h := total_price z (f:=fun _ _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at h
  rw [h]
  refine sum_priced hz fun s hp => ?_
  rw [cross_const,mul_one]
  exact cross_card s (hs s hp).1 (hs s hp).2

lemma price_weight {z : Finset ι → ℝ}
    (hz : ∀ u, 0 ≤ z u) (hs : ∀ u, 0 < z u → 3 ≤ u.card ∧ 3 ≤ uᶜ.card)
    (w : ι → ℝ) {b : ℝ} (hb : ∀ a : Finset ι, 3 ≤ a.card → b ≤ ∑ i ∈ a, w i) :
    (3*(∑ i, w i)+((Fintype.card ι:ℝ)-6)*b)*(∑ s, z s) ≤
      total (fun i j => price z i j*(w i+w j)) := by
  rw [total_price z (f:=fun i j => w i+w j) (fun i j => add_comm _ _)]
  exact sum_priced hz fun s hp => cross_lower w s (hs s hp).1 (hs s hp).2 hb

lemma price_sq {z : Finset ι → ℝ} (hz : ∀ u, 0 ≤ z u) (w : ι → ℝ) :
    total (fun i j => price z i j*(w i*w j)) ≤ (∑ s, z s)*(∑ i, w i)^2/4 := by
  rw [total_price z (f:=fun i j => w i*w j) (fun i j => mul_comm _ _),
    mul_div_assoc, sum_mul]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (cross_prod s) (hz s)

end SteinerMatching
