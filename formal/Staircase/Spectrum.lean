import Staircase.Lower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Sharp endpoint of the lower-spectrum obstruction. At θ = 3/4 a single
ball need not suffice. Instead one fixed finite net covers the rescaled
cylinder, exactly as in the last paragraph of the example in the paper. -/
noncomputable section
namespace Staircase
open Metric Finset Filter Topology
open scoped Classical

/-- A bound on the *number* of small balls, independent of position and radius. -/
lemma uniform_plane_cover (L : ℝ) : ∃ M : ℕ, ∀ (z : E) (ρ : ℝ), 0 < ρ →
    ∃ P : Finset E, P.card ≤ M ∧
      ∀ x : E, eu z x ≤ L * ρ → ∃ y ∈ P, eu y x < ρ := by
  classical
  obtain ⟨T,hT,hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:E) L).totallyBounded (1/4) (by norm_num)
  refine ⟨hT.toFinset.card,fun z ρ hρ => ?_⟩
  let f := fun u : E => z + ρ • u
  refine ⟨hT.toFinset.image f,card_image_le,?_⟩
  intro x hx
  let v := ρ⁻¹ • (x-z)
  have hv : v ∈ closedBall (0:E) L := by
    rw [mem_closedBall,dist_zero_right]
    change ‖ρ⁻¹ • (x-z)‖ ≤ L
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_le_iff₀ hρ,
      ←dist_eq_norm_sub]
    linarith [(eu_compare z x).1,dist_comm x z]
  obtain ⟨u,hu,hd⟩ := Set.mem_iUnion₂.mp (hcov hv)
  refine ⟨f u,mem_image.mpr ⟨u,hT.mem_toFinset.mpr hu,rfl⟩,?_⟩
  have he : f v = x := by simp [f,v,smul_smul,hρ.ne']
  have hd' : dist (f u) x = ρ * dist v u := by
    conv_lhs => rw [←he]
    simp only [f,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos hρ,dist_comm u v]
  have hdu : dist v u < 1/4 := mem_ball.mp hd
  linarith [(eu_compare (f u) x).2,mul_lt_mul_of_pos_left hdu hρ]

def specRadius (n : ℕ) : ℝ := (r^n/8)^3

lemma specRadius_eventually : Tendsto specRadius atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [specRadius] using ((tendsto_pow_atTop_nhds_zero_of_lt_one r_pos.le r_lt).div_const 8).pow 3
  · exact Eventually.of_forall (fun n => by
      change 0 < (r^n/8)^3
      positivity [r_pos])

lemma spec_small_width (n : ℕ) {θ : ℝ} (lo : 3/4 ≤ θ) :
    4*inner n ≤ 16384 * specRadius n ^ θ⁻¹ := by
  have hθ : 0 < θ := by linarith
  have hq : θ⁻¹ ≤ 4/3 := by rw [inv_le_comm₀ hθ (by norm_num)]; norm_num; linarith
  have hr : 0 < r^n/8 := by positivity [r_pos]
  have hsmall : r^n/8 ≤ 1 := by linarith [show r^n ≤ 1 from pow_le_one₀ r_pos.le r_lt.le]
  have ht := Real.rpow_le_rpow_of_exponent_ge hr hsmall (show 3*θ⁻¹ ≤ (4:ℝ) by linarith)
  have he : (r^n/8)^(3*θ⁻¹) = ((r^n/8)^3)^θ⁻¹ := by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul hr.le 3 θ⁻¹)
  rw [he] at ht
  change (r^n/8)^(4:ℝ) ≤ specRadius n ^ θ⁻¹ at ht
  have hh : (r^n/8)^(4:ℝ) = (r^n/8)^4 := Real.rpow_natCast _ 4
  rw [hh] at ht
  have hinner : inner n = (r^n)^4 := by
    rw [inner,b,mul_pow,←pow_mul, Nat.mul_comm 3 n,pow_mul]; ring
  rw [hinner]
  linarith

/-- For every 3/4 ≤ θ < 1, the same explicit planar K fails every positive
lower covering power with the prescribed resolution ρ = R^(1/θ). -/
theorem lower_spectrum_fails (θ : ℝ) (lo : 3/4 ≤ θ) (hi : θ < 1)
    (s c ε : ℝ) (hs : 0 < s) (hc : 0 < c) (hε : 0 < ε) :
    ∃ z ∈ K, ∃ w ∈ K, ∃ R : ℝ, let ρ := R ^ θ⁻¹
      0 < ρ ∧ ρ < R ∧ R < ε ∧ R < eu z w ∧
      ∃ P : Finset E, (∀ x ∈ K, eu z x ≤ R → ∃ y ∈ P, eu y x < ρ) ∧
        (P.card : ℝ) < c * (R/ρ)^s := by
  obtain ⟨M,hm⟩ := uniform_plane_cover 16384
  have hθ : 0 < θ := by linarith
  have hq : 1 < θ⁻¹ := (one_lt_inv₀ hθ).mpr hi
  have hlim := (tendsto_rpow_neg_nhdsGT_zero
    (mul_neg_of_neg_of_pos (sub_neg.mpr hq) hs)).comp specRadius_eventually
  have hzero := tendsto_nhdsWithin_iff.mp specRadius_eventually |>.1
  obtain ⟨n,hcount,hε',hfar⟩ := ((hlim.eventually (eventually_gt_atTop ((M:ℝ)/c))).and
    ((hzero.eventually (gt_mem_nhds hε)).and (hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))))).exists
  let R := specRadius n
  have hr : 0 < R := by dsimp [R,specRadius]; positivity [r_pos]
  have hR : R < 1 := lt_trans hfar (by norm_num)
  have hro : R ≤ outer n/2 := by
    rw [outer_eq]; dsimp [R,specRadius]; nlinarith [pow_pos r_pos n]
  obtain ⟨z,hz,hz'⟩ := crater_eu n
  obtain ⟨w,hw,hw'⟩ := far z
  obtain ⟨P,hP,hcov⟩ := hm z (R^θ⁻¹) (Real.rpow_pos_of_pos hr _)
  refine ⟨z,hz,w,hw,R,Real.rpow_pos_of_pos hr _,Real.rpow_lt_self_of_lt_one hr hR hq,
    hε',lt_of_lt_of_le hfar hw',P,?_,?_⟩
  · intro x hx ha
    exact hcov x ((hz' x hx (ha.trans hro)).le.trans (spec_small_width n lo))
  · have hlim' : (M:ℝ)/c < R^((1-θ⁻¹)*s) := hcount
    rw [Real.rpow_mul hr.le,Real.rpow_sub hr,Real.rpow_one] at hlim'
    exact (show (P.card:ℝ) ≤ M by exact_mod_cast hP).trans_lt
      (by simpa [mul_comm] using (div_lt_iff₀ hc).mp hlim')

end Staircase
