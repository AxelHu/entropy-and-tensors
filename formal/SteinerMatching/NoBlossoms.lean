import SteinerMatching.Sharp

/-! Exclusion of every priced split in the equality case. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

lemma weak_payment {d z v b T : ℝ} (hd : 0 < d) (hz : z ≤ 5/18)
    (hv : bill d z ≤ v) (hr : v^2 ≤ d*b) (ht : T ≤ 2*(1-(v-1)^2-b)) :
    T ≤ (8-4*z)*bill d z*z := by
  have he : (d+1)*bill d z = 2*d*(1-z)^2 := by
    unfold bill
    rw [← mul_assoc,mul_div_cancel₀ _ (show d+1 ≠ 0 by positivity)]
  have ha : d < (d+1)*bill d z := by
    rw [he]
    nlinarith only [mul_pos hd (show 0 < 2*(1-z)^2-1 by nlinarith)]
  have hp := mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ (d+1)*(v+bill d z)-2*d by
    linarith only [ha,mul_le_mul_of_nonneg_left hv (show 0 ≤ d+1 by positivity)])
  apply le_of_mul_le_mul_left _ hd
  linarith only [hp,hr,mul_le_mul_of_nonneg_left ht hd.le,
    congrArg (fun x => x*bill d z) he]

variable [Fintype ι] [DecidableEq ι]
namespace Table
local notation "k" => (Fintype.card ι : ℝ)
local notation "d" => (finrank ℝ E : ℝ)
variable (a : Table ι)

variable [FiniteDimensional ℝ E]
lemma weak_bound (p : ι → E) (hk : 0 < k) (hd : 0 < d)
    (hx : ∀ i j, a.x i j = dist (p i) (p j)) (hz : a.Z ≤ 5/18)
    (hcost : ∀ u : E, factor d*(1-a.Z) ≤ ∑ i, dist (p i) u) :
    bill d a.Z*a.W ≤ a.variance ∧
    (∑ s, a.z s*cross s a.g) ≤ (8-4*a.Z)*bill d a.Z*a.Z := by
  obtain ⟨q,hq⟩ := a.recenter p hk
  let y := fun i => p i-q
  let w := fun i => (a.r i)⁻¹
  have hl : ∀ i j, a.x i j = dist (y i) (y j) := by
    intro i j
    simp only [y,hx,dist_eq_norm, sub_sub_sub_cancel_right]
  have hv : bill d a.Z ≤ quad w y := by
    rw [bill_factor hd.le]
    refine le_trans ?_ (centered_cost a.pos a.norm y)
    have hm := hcost q
    simp only [dist_eq_norm] at hm
    exact pow_le_pow_left₀ (mul_nonneg (factor_pos hd).le (by linarith)) hm 2
  constructor
  · have he : a.variance = quad w y*a.W := by
      unfold variance
      simp_rw [hl]
      exact centered_first hq
    rw [he]
    exact mul_le_mul_of_nonneg_right hv ((sq_nonneg _).trans a.W_lower)
  have hs := a.g_total
  simp_rw [hl] at hs
  have ht := hs.trans (centered_second a.pos a.norm hq)
  have hr := trace_rank (stdOrthonormalBasis ℝ E) w y
  rw [Fintype.card_fin] at hr
  exact weak_payment hd hz hv hr ht

variable [Nontrivial E] [Nonempty ι]
lemma no_blossoms (p : ι → E) (hd : 3 ≤ finrank ℝ E) (he : Even (Fintype.card ι))
    (hx : ∀ i j, a.x i j = dist (p i) (p j))
    (hcut : ∀ s, 0 < a.z s → Odd s.card ∧ s.card ≤ sᶜ.card)
    (ht : ∀ s, 0 < a.z s → s.card=3 → a.Tight s)
    (hf : ∀ q : E, factor d*(1-a.Z) ≤ ∑ i, dist (p i) q) : a.Z=0 := by
  have hk : 0 < k := by exact_mod_cast Fintype.card_pos
  have hd' : 0 < d := by exact_mod_cast show 0 < finrank ℝ E by omega
  by_cases hz : ∃ s, 0 < a.z s
  · obtain ⟨s,hs⟩ := hz
    have hk6 : 6 ≤ k := by
      obtain ⟨ha,hb⟩ := a.sides s hs
      have ha' : 3 ≤ (s.card:ℝ) := by exact_mod_cast ha
      have hb' : 3 ≤ (sᶜ.card:ℝ) := by exact_mod_cast hb
      linarith only [ha',hb',side_sum s]
    have hZ : 0 < a.Z := hs.trans_le (single_le_sum (f:=a.z) (fun i _ => a.nonneg i) (mem_univ s))
    obtain ⟨hv,hp⟩ := a.weak_bound p hk hd' hx (a.cap_small hk6) hf
    exfalso
    exact a.forbid hd he hZ hv (a.avg p hx hf hk6) hp hcut
      (fun t h => a.negative p hx t (by have := (a.sides t h).1;omega))
      (a.center p hx hf) (fun t h h3 => a.triple_center p hx hf h h3 (ht t h h3))
  push Not at hz
  have h0 : ∀ s, a.z s=0 := fun s => le_antisymm (hz s) (a.nonneg s)
  simp [Z,h0]

end Table
end SteinerMatching
