import PlaneDiameter.UpperGridData
import PlaneDiameter.Tables

/-! Relate the seed angles of the executable integer table to the exact
arcs appearing in the real-valued geometric argument. -/

namespace PlaneDiameter.UpperGridAngles

open UpperTaylor UpperCoordinates UpperGridData
open scoped Real

noncomputable def param (m : ℕ) (k : Fin 3 → ℕ) : Param := fun j => (k j:ℝ)/m

noncomputable def innerRealAngle (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) : ℝ :=
  let l : ℝ := innerParts n
  angle (param m k) (stamp n) j + beta (stamp n) * ((2*(i:ℝ)-l)/l)

noncomputable def outerRealAngle (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) : ℝ :=
  angle (param m k) (stamp n) j + 2*beta (stamp n) +
    stamp n * ((((m:ℝ)-(k j:ℝ))*(i:ℝ))/(m * (outerParts n m (k j):ℝ)))

noncomputable def exactCoord (n m : ℕ) (k : Fin 3 → ℕ) : Label → ℂ
  | .inner j i => circle (innerRealAngle n m k j i) -
      ((radius (beta (stamp n)) : ℝ) : ℂ) * circle (angle (param m k) (stamp n) j)
  | .outer j i => ((radius (beta (stamp n)) : ℝ) : ℂ) * circle (outerRealAngle n m k j i)

private theorem beta_difference (n : ℕ) :
    beta (stamp n) - (betaSeed n:ℝ) = (Real.pi - (piSeed:ℝ))/6 := by
  unfold beta stamp betaSeed thetaSeed
  push_cast
  ring

private theorem angle_difference (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (hm : 0 < m) :
    angle (param m k) (stamp n) j - (angleSeed n m k j:ℝ) =
      ((2*(j.val:ℝ))/3)*(Real.pi-(piSeed:ℝ)) := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold angle param stamp angleSeed thetaSeed center slope
  push_cast
  field_simp
  ring

private theorem inner_difference (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (hm : 0 < m) :
    innerRealAngle n m k j i - (innerAngleSeed n m k j i:ℝ) =
      ((2*(j.val:ℝ))/3 + ((2*(i:ℝ)-innerParts n)/innerParts n)/6) *
        (Real.pi-(piSeed:ℝ)) := by
  unfold innerRealAngle innerAngleSeed
  push_cast
  linear_combination angle_difference n m k j hm +
    ((2*(i:ℝ)-innerParts n)/innerParts n) * beta_difference n

private theorem outer_difference (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (hm : 0 < m) :
    outerRealAngle n m k j i - (outerAngleSeed n m k j i:ℝ) =
      ((2*(j.val:ℝ))/3 + 1/3)*(Real.pi-(piSeed:ℝ)) := by
  unfold outerRealAngle outerAngleSeed stamp thetaSeed
  push_cast
  have hA := angle_difference n m k j hm
  have hB := beta_difference n
  unfold stamp at hA hB
  linear_combination hA + 2 * hB

private theorem fin3_bound (j : Fin 3) : (j.val:ℝ) ≤ 2 := by
  exact_mod_cast (show j.val ≤ 2 from by omega)

private theorem angle_small (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3)
    (hm : 0 < m) : |angle (param m k) (stamp n) j - (angleSeed n m k j:ℝ)| ≤ 1/(10:ℝ)^19 := by
  rw [angle_difference n m k j hm, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (4/3:ℝ) * (1/(10:ℝ)^20) :=
      mul_le_mul (by linarith [fin3_bound j]) pi_seed_error (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

private theorem beta_small (n : ℕ) : |beta (stamp n)-(betaSeed n:ℝ)| ≤ 1/(10:ℝ)^19 := by
  rw [beta_difference, abs_div, abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact (div_le_div_of_nonneg_right pi_seed_error (by norm_num)).trans (by norm_num)

private theorem inner_factor {n i : ℕ} (hm₀ : 0 < innerParts n) (hi : i ≤ innerParts n) :
    |((2*(i:ℝ)-innerParts n)/innerParts n)| ≤ 1 := by
  have hmR : 0 < (innerParts n:ℝ) := by exact_mod_cast hm₀
  have hiR : (i:ℝ) ≤ innerParts n := by exact_mod_cast hi
  rw [abs_le, le_div_iff₀ hmR, div_le_iff₀ hmR]
  constructor <;> linarith [show (0:ℝ) ≤ i from by positivity]

private theorem inner_small (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ)
    (hm : 0 < m) (hl₀ : 0 < innerParts n) (hi : i ≤ innerParts n) :
    |innerRealAngle n m k j i - (innerAngleSeed n m k j i:ℝ)| ≤ 1/(10:ℝ)^19 := by
  rw [inner_difference n m k j i hm, abs_mul]
  have hh : |(2*(j.val:ℝ))/3+((2*(i:ℝ)-innerParts n)/innerParts n)/6| ≤ 3/2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*(j.val:ℝ)/3), abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<6)]
    linarith [fin3_bound j,inner_factor hl₀ hi]
  exact (mul_le_mul hh pi_seed_error (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem outer_small (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ)
    (hm : 0 < m) :
    |outerRealAngle n m k j i - (outerAngleSeed n m k j i:ℝ)| ≤ 1/(10:ℝ)^19 := by
  rw [outer_difference n m k j i hm, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (5/3:ℝ) * (1/(10:ℝ)^20) :=
      mul_le_mul (by linarith [fin3_bound j]) pi_seed_error (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

private theorem stamp_small {n : ℕ} (hn : n ≤ 28) : 0 ≤ stamp n ∧ stamp n ≤ 8/5 := by
  have hnR : (n:ℝ) ≤ 28 := by exact_mod_cast hn
  refine ⟨by unfold stamp; positivity, ?_⟩
  unfold stamp
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ n by positivity) hnR 2
  norm_num at hsq
  linarith

private theorem beta_range {n : ℕ} (hn : n ≤ 28) :
    0 ≤ beta (stamp n) ∧ beta (stamp n) ≤ Real.pi/6 := by
  have h := stamp_small hn
  unfold beta
  constructor <;> linarith [Real.pi_gt_three,h.1,h.2]

theorem cos_lower {n : ℕ} (hn : n ≤ 28) : 1/2 ≤ Real.cos (beta (stamp n)) := by
  have h := beta_range hn
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h.1 (by linarith [Real.pi_pos])
    (by linarith [h.2,Real.pi_pos])

private theorem abs_angle_bound (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3)
    (hm : 0 < m) (hk : ∀ j, k j ≤ m) (hn : n ≤ 28) :
    |angle (param m k) (stamp n) j| ≤ (4*Real.pi)/3+stamp n/3 := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have h0 (l : Fin 3) : 0 ≤ param m k l := by unfold param; positivity
  have h1 (l : Fin 3) : param m k l ≤ 1 := by
    unfold param
    rw [div_le_iff₀ hmR,one_mul]
    exact_mod_cast hk l
  have hs : |slope (param m k) j| ≤ 1/3 := by
    unfold slope
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (by norm_num)
    · linarith [h0 j,h1 (j-1)]
    · linarith [h1 j,h0 (j-1)]
  unfold angle
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (stamp_small hn).1]
  have hc : |center j| ≤ (4*Real.pi)/3 := by
    unfold center
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = ((2*Real.pi)/3)*(j.val:ℝ) := by ring
      _ ≤ ((2*Real.pi)/3)*2 := mul_le_mul_of_nonneg_left (fin3_bound j) (by positivity)
      _ = _ := by ring
  exact add_le_add hc ((mul_le_mul_of_nonneg_right hs (stamp_small hn).1).trans_eq (by ring))

private theorem near_seed (s : ℚ) (a : ℝ) (ha : |a| ≤ 69/10)
    (h : |a-(s:ℝ)| ≤ 1/(10:ℝ)^19) : |(snapped s : ℝ)| ≤ 7 := by
  have hf : |(s:ℝ) - (snapped s:ℝ)| ≤ 1/(scale:ℝ) := by
    simpa [snapped] using snap_error scale (by decide) s
  have hz := abs_sub_le (snapped s:ℝ) (s:ℝ) (0:ℝ)
  rw [sub_zero,sub_zero,abs_sub_comm (snapped s:ℝ)] at hz
  have hs := abs_sub_le (s:ℝ) a (0:ℝ)
  rw [sub_zero,sub_zero,abs_sub_comm (s:ℝ)] at hs
  norm_num [scale] at hf
  linarith

private theorem outer_factor {n m a i : ℕ} (hm : 0 < m)
    (ha : a ≤ m) (hd : 0 < outerParts n m a) (hi : i ≤ outerParts n m a) :
    |((((m:ℝ)-(a:ℝ))*(i:ℝ))/(m * (outerParts n m a:ℝ)))| ≤ 1 := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hdR : (0:ℝ) < outerParts n m a := by exact_mod_cast hd
  have haR : (a:ℝ) ≤ m := by exact_mod_cast ha
  have hiR : (i:ℝ) ≤ outerParts n m a := by exact_mod_cast hi
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr haR) (by positivity)) (mul_pos hmR hdR).le),
    div_le_iff₀ (mul_pos hmR hdR), one_mul]
  exact mul_le_mul (sub_le_self _ (by positivity)) hiR (by positivity) hmR.le

private theorem inner_angle_bound (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ)
    (hn : n ≤ 28) (hm : 0 < m) (hk : ∀ j, k j ≤ m)
    (hd : 0 < innerParts n) (hi : i ≤ innerParts n) :
    |innerRealAngle n m k j i| ≤ 69/10 := by
  unfold innerRealAngle
  dsimp
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (beta_range hn).1]
  have hprod := mul_le_mul_of_nonneg_left (inner_factor hd hi) (beta_range hn).1
  rw [mul_one] at hprod
  have hh := add_le_add (abs_angle_bound n m k j hm hk hn) hprod
  apply hh.trans
  linarith [Real.pi_lt_d2,(stamp_small hn).2,(beta_range hn).2]

private theorem outer_angle_bound (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ)
    (hn : n ≤ 28) (hm : 0 < m) (hk : ∀ j, k j ≤ m)
    (hd : 0 < outerParts n m (k j)) (hi : i ≤ outerParts n m (k j)) :
    |outerRealAngle n m k j i| ≤ 69/10 := by
  unfold outerRealAngle
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (stamp_small hn).1]
  have hprod := mul_le_mul_of_nonneg_left (outer_factor hm (hk j) hd hi) (stamp_small hn).1
  rw [mul_one] at hprod
  have hsum := (abs_add_le (angle (param m k) (stamp n) j) (2*beta (stamp n))).trans
    (add_le_add (abs_angle_bound n m k j hm hk hn) (by
      rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (beta_range hn).1)]))
  apply (add_le_add hsum hprod).trans
  unfold beta
  linarith [Real.pi_lt_d2,(stamp_small hn).2]

/-- Every rounded Cartesian label of the table is within three output
units of its exact counterpart on the specified real arc. -/
theorem rounded_coord (n m : ℕ) (k : Fin 3 → ℕ) (label : Label)
    (hn : n ≤ 28) (hm : 0 < m) (hk : ∀ j, k j ≤ m)
    (hl : label ∈ upperLabels n m k) :
    ‖exactCoord n m k label - scaled (coord n m k label)‖ ≤ 3/(outputScale:ℝ) := by
  have hβ := beta_small n
  have hβ' : |(snapped (betaSeed n):ℝ)| ≤ 7 := near_seed _ _ (by
    rw [abs_of_nonneg (beta_range hn).1]; linarith [Real.pi_lt_d2,(beta_range hn).2]) hβ
  obtain ⟨j,_,hh⟩ := List.mem_flatMap.mp hl
  rcases List.mem_append.mp hh with hi|ho
  · obtain ⟨i,him,rfl⟩ := List.mem_map.mp hi
    have hit := List.mem_range.mp him
    have hφ := angle_small n m k j hm
    have hφ' := near_seed _ _ ((abs_angle_bound n m k j hm hk hn).trans (by
      linarith [Real.pi_lt_d2,(stamp_small hn).2])) hφ
    change ‖_ - scaled (innerDigits _ _ _)‖ ≤ _
    unfold exactCoord radius
    exact inner_point_error _ _ _ _ _ _ hβ' hβ
      (near_seed _ _ (inner_angle_bound n m k j i hn hm hk (by omega) hit.le)
        (inner_small n m k j i hm (by omega) hit.le))
      (inner_small n m k j i hm (by omega) hit.le)
      hφ' hφ (cos_lower hn)
  · obtain ⟨i,him,rfl⟩ := List.mem_map.mp ho
    have hit := List.mem_range.mp him
    have hs := outer_small n m k j i hm
    change ‖_ - scaled (outerDigits _ _)‖ ≤ _
    unfold exactCoord radius
    exact outer_point_error _ _ _ _ hβ' hβ
      (near_seed _ _ (outer_angle_bound n m k j i hn hm hk (by omega) hit.le) hs)
      hs (cos_lower hn)

end PlaneDiameter.UpperGridAngles
