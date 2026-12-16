import TriangleClouds.Pack
import TriangleClouds.Definition
import TriangleClouds.Box

noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def gap (p : ℝ) := Real.log (speed p) / -Real.log p⁻¹

variable {K : Set Space} {p : ℝ} (hp : Root p)
include hp

lemma Root.gap_pos : 0 < gap p := div_pos (Real.log_pos hp.speed_gt)
  (neg_pos.mpr (Real.log_neg hp.invpos hp.lt))

lemma fine_bounds (n : ℕ) :
    fine p n ≤ 2*(p⁻¹)^n ∧ fine p n ≤ (2*(p⁻¹)^n)^(1+gap p) := by
  have hw : fine p n ≤ (2:ℝ)⁻¹^n := by linarith [hp.small_sep n,hp.small_pos n]
  have ht := pow_pos hp.invpos n
  have hu : (2:ℝ)⁻¹^n ≤ (p⁻¹)^n :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hp.large]) _
  have he : gap p * (-Real.log p⁻¹) = Real.log (speed p) :=
    div_mul_cancel₀ _ (neg_pos.mpr (Real.log_neg hp.invpos hp.lt)).ne'
  rw [speed,Real.log_mul (by norm_num) hp.invpos.ne'] at he
  refine ⟨by linarith,hw.trans (le_trans ?_ (Real.rpow_le_rpow ht.le
    (show (p⁻¹)^n ≤ 2*(p⁻¹)^n by linarith) (by linarith [hp.gap_pos] : 0 ≤ 1+gap p)))⟩
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow ht,Real.log_pow,Real.log_pow,Real.log_inv]
  linarith [congrArg (fun x : ℝ => (n:ℝ)*x) he]

lemma full_rate (hf : Fixed (F p⁻¹) K) (hz : 0 ∈ K) :
    localRate K (gap p) = 2 := by
  refine le_antisymm (local_le (two_admissible _ _)) (le_local ?_)
  rintro s ⟨_,C,ρ,hC,hρ,_,hc⟩
  by_contra! ha
  have hg : 0 < (2-s) * Real.log (speed p) :=
    mul_pos (sub_pos.mpr ha) (Real.log_pos hp.speed_gt)
  let L := (Real.log 3 + Real.log C + s*Real.log (2/width p)) /
        ((2-s) * Real.log (speed p))
  obtain ⟨n,hn,hx⟩ := (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop L)).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.invpos.le hp.lt).eventually
        (gt_mem_nhds (half_pos hρ)))).exists
  obtain ⟨h₀,h₁⟩ := fine_bounds hp n
  obtain ⟨x,hxK,hl⟩ := count hp hf hz n
  have hs : 0 < speed p := by linarith [hp.speed_gt]
  have hw := hp.width_pos
  have hu := hl.trans (hc x hxK _ _ (hp.small_pos n) h₀ h₁ (by linarith))
  have e : 2*(p⁻¹)^n / fine p n = 2/width p * speed p ^ n := by
    rw [fine,speed,mul_pow,inv_pow (2:ℝ) n]
    field_simp
  rw [e] at hu
  have hr := Real.log_le_log (by positivity) hu
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,Real.log_mul hC.ne'
    (by positivity),Real.log_rpow (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hr
  norm_num at hr
  linarith [(div_lt_iff₀ hg).mp hn]

lemma full (hf : Fixed (F p⁻¹) K) (hz : 0 ∈ K) : quasiAssouad K = 2 :=
  le_antisymm (dim_le_two K) ((full_rate hp hf hz).symm.le.trans (local_le_dim K hp.gap_pos))

lemma strict_bound : similarityValue p⁻¹ < 2 := by
  rw [similarityValue,lt_iff_not_ge,not_le]
  rw [div_lt_iff₀ (neg_pos.mpr (Real.log_neg hp.invpos hp.lt)),Real.log_inv,neg_neg]
  have e := Real.log_lt_log (by norm_num) hp.square
  rw [Real.log_pow] at e
  norm_num at e
  exact e

end TriangleClouds
