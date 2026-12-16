import SlopeClouds.Dimensions

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def anchor (v z : ℝ) := pointAt v 1 0 0 z
def width (v : ℝ) := q 7 * ((1+v)/denom v)

lemma anchor_mem (v : ℝ) {z : ℝ} (hz : z ∈ C) : anchor v z ∈ imageAt v :=
  ⟨_, graph_mem (by decide : 0 < 1) (by decide : 0 < divisions 1)
    (by decide : 0 < rows 1) hz,rfl⟩

variable {v θ : ℝ}

lemma width_bounds (hv : 4 ≤ v) : q 7 ≤ width v ∧ width v ≤ 1 := by
  have hv' : 0 ≤ v := by linarith
  constructor
  · exact le_mul_of_one_le_right (q_pos _).le ((one_le_div (denom_pos v)).mpr (denom_hi hv'))
  have h : (1+v)/denom v ≤ 2 :=
    (div_le_iff₀ (denom_pos v)).mpr (by linarith [denom_mid hv'])
  unfold width
  linarith [mul_le_mul_of_nonneg_left h (q_pos 7).le,q_bound (by norm_num : 0 < 7)]

lemma anchor_dist (hv : 4 ≤ v) (z t : ℝ) :
    dist (anchor v z) (anchor v t) = width v * |z-t| := by
  have h := denom_pos v
  rw [anchor,anchor,Real.dist_eq,← mul_left_inj' h.ne',read_gap]
  have e : (((0:ℕ):ℝ)+z-(0:ℕ)-t)*q (7*1)+(v-slope 1 0)*q (5*1)*
      (dot (2*1) 0 z - dot (2*1) 0 t) = q 7*(1+v)*(z-t) := by
    rw [q_52 1]
    simp only [Nat.mul_one, Nat.cast_zero,slope,dot,bead_zero]
    ring
  rw [e,abs_mul,abs_of_pos (mul_pos (q_pos _) (by linarith : 0 < 1+v)),width]
  field_simp

lemma anchor_lower (hv : 4 ≤ v) {R u : ℝ} (hu : 0 < u) (hu' : u ≤ R)
    (hR : R ≤ 1) :
    (R/u)^(1/2:ℝ) ≤ 1024*
    (N (imageAt v ∩ closedBall (anchor v 0) R) u:ℝ) := by
  obtain ⟨n,hn,h'⟩ := outer_scale (hu.trans_le hu') hR
  let S := q n * width v /4
  have hW := width_bounds hv
  have hs : 0 < S := by
    have hw := (q_pos 7).trans_le hW.1
    unfold S
    exact div_pos (mul_pos (q_pos n) hw) (by norm_num)
  have hh : S ≤ R := by
    unfold S
    linarith [mul_le_of_le_one_right (q_pos n).le hW.2]
  have hq : R ≤ 65536*S := by
    unfold S
    have hm := mul_le_mul_of_nonneg_left hW.1 (q_pos n).le
    norm_num [show q 7 = 1/16384 by norm_num [q]] at hm
    linarith
  let X := imageAt v ∩ closedBall (anchor v 0) R
  have finish (a : ℝ) (ha : 0 ≤ a) (hg : a ≤ (N X u:ℝ)) (he : S ≤ 8*a^2*u) :
      (R/u)^(1/2:ℝ) ≤ 1024*(N X u:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 1024))
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ hu]
    linarith [mul_nonneg (sq_nonneg a) hu.le]
  by_cases he : S ≤ 2*u
  · have hm : ∀ _ : Fin 1, anchor v 0 ∈ X :=
      fun _ => ⟨anchor_mem v C_zero,mem_closedBall_self (hu.trans_le hu').le⟩
    have hc := pack_N (x:=anchor v 0) hu (fun _ : Fin 1 => anchor v 0) hm
        (by intro i j h; exact False.elim (h (Subsingleton.elim i j)))
    rw [Fintype.card_fin,Nat.cast_one] at hc
    exact finish 1 zero_le_one hc (by linarith)
  obtain ⟨m,hm,hm'⟩ := outer_scale (r:=2*u/S) (by positivity)
    ((div_le_one hs).mpr (not_le.mp he).le)
  let f : Fin (2^m) → ℝ := fun i => anchor v (dot (n+1) 0 (bead m i.val))
  have hd (i : Fin (2^m)) : f i ∈ X := by
    have ht := bead_C i.isLt
    refine ⟨anchor_mem _ (dot_C (by positivity) ht),mem_closedBall.mpr ?_⟩
    rw [show f i = _ from rfl,anchor_dist hv, dot,bead_zero,zero_add,sub_zero,
      abs_mul,abs_of_pos (q_pos _),q_succ]
    have hb : |bead m i.val| ≤ 1 := by
      rw [abs_of_nonneg (C_mem ht).1]
      exact (C_mem ht).2
    have hw := (q_pos 7).trans_le hW.1
    exact le_trans (by rw [← mul_assoc,mul_comm (width v),div_mul_eq_mul_div]
                       exact mul_le_of_le_one_right hs.le hb) hh
  have hp (i j : Fin (2^m)) (hne : i ≠ j) : 2*u < dist (f i) (f j) := by
    unfold f
    rw [anchor_dist hv,dot,dot,bead_zero,zero_add,zero_add,←mul_sub,abs_mul,
      abs_of_pos (q_pos _),q_succ,← mul_assoc,mul_comm (width v),div_mul_eq_mul_div]
    have hsig := bead_sep i.isLt j.isLt (Fin.val_ne_of_ne hne)
    change 2*u < S*_
    linarith [mul_le_mul_of_nonneg_left hsig hs.le, (div_le_iff₀ hs).mp hm,hu]
  have hc := pack_N (x:=anchor v 0) hu f hd hp
  rw [Fintype.card_fin] at hc
  apply finish _ (by positivity) hc
  have hm'' : q m * S < 8*u := by
    rw [←lt_div_iff₀ hs]
    linarith [show 4*(2*u/S) = 8*u/S by ring]
  push_cast
  rw [← pow_mul,mul_comm m,pow_mul]
  norm_num
  have ha := mul_lt_mul_of_pos_right hm'' (show (0:ℝ)<4^m by positivity)
  linarith [show q m * S * 4^m = S by rw [mul_right_comm,q_mul,one_mul]]

end SlopeClouds
