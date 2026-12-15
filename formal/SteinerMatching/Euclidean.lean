import SteinerMatching.Angular
import SteinerMatching.Rank
import SteinerMatching.SplitMetric
import SteinerMatching.Center

/-! The star bound for a normalized metric certificate. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

variable [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] [Nonempty ι]
local notation "k" => (Fintype.card ι : ℝ)
local notation "d" => (finrank ℝ E : ℝ)
variable (a : Table ι)

lemma Table.work (p : ι → E) (hx : ∀ i j, a.x i j = dist (p i) (p j))
    {f : ℝ} (hf : ∀ q : E, f ≤ ∑ i, dist (p i) q) (hp : 0 ≤ f) :
    (k*f)^2 ≤ 2*total a.x*(k-tri k*a.Z) := by
  obtain ⟨y,hy⟩ := find_center p
  let x := fun i => p i-y
  have hc : ∀ z, (∑ i, ‖x i‖) ≤ ∑ i, ‖x i-z‖ := by
    intro z
    simpa only [dist_eq_norm,← sub_sub,x] using hy (y+z)
  obtain ⟨u,hu,hux,hs⟩ := balance x hc
  have hd : ∀ i j, a.x i j = dist (x i) (x j) := by
    intros;simp [hx,x]
  have hh := work_bound x u hs hux hu _ hd
  have hl : f ≤ ∑ i, ‖x i‖ := by simpa only [dist_eq_norm] using hf y
  have he : 0 ≤ total a.x :=
    div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => a.len i j) (by norm_num)
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity)) 2).trans
    (hh.trans (mul_le_mul_of_nonneg_left (a.angular hs hu) (by positivity)))

lemma Table.avg (p : ι → E) (hx : ∀ i j, a.x i j = dist (p i) (p j))
    (hf : ∀ q : E, factor d*(1-a.Z) ≤ ∑ i, dist (p i) q) (hk : 6 ≤ k) :
    bill d a.Z/(1-alpha k*a.Z) ≤ 2*total a.x/k := by
  have hq := a.cap_small hk
  have hp : 0 < k := by linarith
  have ha : 0 < 1-alpha k*a.Z := by nlinarith [(alpha_bounds hk).2,a.Z_nonneg]
  have ht := a.work p hx hf (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  rw [mul_pow,mul_pow,factor_sq (by positivity)] at ht
  rw [div_le_div_iff₀ ha hp]
  apply le_of_mul_le_mul_left _ hp
  unfold bill alpha
  field_simp at ht ⊢
  linarith only [ht]

variable [Nontrivial E]

lemma Table.euclidean (p : ι → E) (hd : 3 ≤ finrank ℝ E) (he : Even (Fintype.card ι))
    (hx : ∀ i j, a.x i j = dist (p i) (p j))
    (hcut : ∀ s, 0 < a.z s → Odd s.card ∧ s.card ≤ sᶜ.card)
    (ht : ∀ s, 0 < a.z s → s.card=3 → a.Tight s) :
    ∃ y : E, (∑ i, dist (p i) y) ≤ factor d*(1-a.Z) := by
  by_contra! hn
  have hf := fun q => (hn q).le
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
    obtain ⟨hv,hp⟩ := a.payment p hk hd' hx (a.cap_small hk6) hn
    exact a.forbid hd he hZ hv (a.avg p hx hf hk6) hp.le hcut
      (fun t h => a.negative p hx t (by have := (a.sides t h).1;omega))
      (a.center p hx hf) (fun t h h3 => a.triple_center p hx hf h h3 (ht t h h3))
  push Not at hz
  have h0 : ∀ s, a.z s=0 := fun s => le_antisymm (hz s) (a.nonneg s)
  have hZ : a.Z=0 := by simp [Z,h0]
  have hp := (a.payment p hk hd' hx (by rw [hZ];norm_num) hn).2
  simp [h0,hZ] at hp

end SteinerMatching
