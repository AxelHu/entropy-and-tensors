import PlaneDiameter.UpperGridAngles
import PlaneDiameter.UpperEndpoints

/-! The finite grid of left endpoints contains all endpoint marks for
the interpolating subdivision, including the omitted closing labels. -/

namespace PlaneDiameter.UpperMarks

open UpperCoordinates UpperGridData UpperGridAngles UpperEndpoints

noncomputable def gridSet (n m : ℕ) (k : Fin 3 → ℕ) : Set ℂ :=
  exactCoord n m k '' {x | x ∈ upperLabels n m k}

private theorem inner_round_up {n : ℕ} (hn : 0 < n) :
    524 ≤ innerParts n*n := by
  have hh := Nat.mod_add_div (524+n-1) n
  have hr := Nat.mod_lt (524+n-1) hn
  rw [Nat.mul_comm n] at hh
  unfold innerParts
  omega

private theorem outer_round_up (n m a : ℕ) (hm : 0 < m) :
    n*(m-a) ≤ outerParts n m a*m := by
  have hh := Nat.mod_add_div (n*(m-a)+m-1) m
  have hr := Nat.mod_lt (n*(m-a)+m-1) hm
  rw [Nat.mul_comm m] at hh
  unfold outerParts
  omega

private theorem inner_pos {n : ℕ} (hn : 0 < n) : 0 < innerParts n := by
  by_contra! h
  have he : innerParts n = 0 := by omega
  simpa [he] using inner_round_up hn

private theorem in_inner (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ)
    (hi : i < innerParts n) : exactCoord n m k (.inner j i) ∈ gridSet n m k := by
  refine ⟨.inner j i, List.mem_flatMap.mpr ⟨j,by simp,?_⟩,rfl⟩
  exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

private theorem in_outer (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ)
    (hi : i < outerParts n m (k j)) : exactCoord n m k (.outer j i) ∈ gridSet n m k := by
  refine ⟨.outer j i, List.mem_flatMap.mpr ⟨j,by simp,?_⟩,rfl⟩
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

private theorem outer_mark (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (hm : 0 < m) :
    exactCoord n m k (.outer j i) =
      turn (angle (param m k) (stamp n) j+2*beta (stamp n) +
        (i:ℝ)*(stamp n*(1-param m k j)/outerParts n m (k j))) *
        (radius (beta (stamp n)):ℂ) := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha :
      stamp n*((((m:ℝ)-(k j:ℝ))*(i:ℝ))/(m*(outerParts n m (k j):ℝ))) =
        (i:ℝ)*(stamp n*(1-(k j:ℝ)/m)/outerParts n m (k j)) := by
    by_cases hd : outerParts n m (k j) = 0
    · simp [hd]
    · have hR : (outerParts n m (k j):ℝ) ≠ 0 := by exact_mod_cast hd
      field_simp
  simp only [exactCoord, UpperTaylor.circle, turn, outerRealAngle, param]
  rw [ha]
  exact mul_comm _ _

private theorem inner_mark (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) (hn : 0<n) :
    exactCoord n m k (.inner j i) =
      opposite (param m k) (stamp n) j +
        turn (angle (param m k) (stamp n) j-beta (stamp n) +
          (i:ℝ)*(2*beta (stamp n)/innerParts n)) := by
  have hd : (innerParts n : ℝ) ≠ 0 := by exact_mod_cast (inner_pos hn).ne'
  have ha : innerRealAngle n m k j i =
      angle (param m k) (stamp n) j-beta (stamp n) +
        (i:ℝ)*(2*beta (stamp n)/innerParts n) := by
    unfold innerRealAngle
    field_simp
    ring
  simp only [exactCoord, opposite, radial, UpperTaylor.circle, turn]
  rw [ha,Complex.real_smul,sub_eq_add_neg,add_comm]

private theorem outer_zero (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (hm : 0 < m) :
    exactCoord n m k (.outer j 0) =
      (radius (beta (stamp n)):ℂ) * turn (angle (param m k) (stamp n) j+2*beta (stamp n)) := by
  rw [outer_mark n m k j 0 hm]
  push_cast
  rw [zero_mul,add_zero,mul_comm]

private theorem inner_zero (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3)
    (hn : 0<n) (hCos : Real.cos (beta (stamp n)) ≠ 0) :
    exactCoord n m k (.inner j 0) =
      (radius (beta (stamp n)):ℂ) * turn (angle (param m k) (stamp n) j-2*beta (stamp n)) := by
  rw [inner_mark n m k j 0 hn]
  push_cast
  rw [zero_mul,add_zero,opposite,radial,Complex.real_smul,add_comm,← sub_eq_add_neg]
  exact inner_from_outer_start _ _ hCos

private theorem inner_full (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3)
    (hn : 0<n) (hm : 0<m) (hCos : Real.cos (beta (stamp n)) ≠ 0) :
    exactCoord n m k (.inner j (innerParts n)) = exactCoord n m k (.outer j 0) := by
  have hd : (innerParts n : ℝ) ≠ 0 := by exact_mod_cast (inner_pos hn).ne'
  rw [inner_mark n m k j (innerParts n) hn,outer_zero n m k j hm]
  rw [mul_div_cancel₀ _ hd,opposite,radial,Complex.real_smul,add_comm,← sub_eq_add_neg]
  rw [show angle (param m k) (stamp n) j-beta (stamp n)+2*beta (stamp n) =
    angle (param m k) (stamp n) j+beta (stamp n) by ring]
  exact inner_to_outer_end _ _ hCos

private theorem outer_full (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3)
    (hn : 0<n) (hm : 0<m) (hCos : Real.cos (beta (stamp n)) ≠ 0)
    (hk : Triangle (param m k)) (hd : 0 < outerParts n m (k j)) :
    exactCoord n m k (.outer j (outerParts n m (k j))) =
      exactCoord n m k (.inner (j+1) 0) := by
  have hR : (outerParts n m (k j):ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [outer_mark n m k j _ hm,inner_zero n m k (j+1) hn hCos]
  rw [mul_div_cancel₀ _ hR,outer_to_next_inner _ hk,mul_comm]

private theorem outer_collapsed (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3)
    (hn : 0<n) (hm : 0<m) (hCos : Real.cos (beta (stamp n)) ≠ 0)
    (hk : Triangle (param m k)) (hw : stamp n*(1-param m k j) = 0) :
    exactCoord n m k (.outer j 0) = exactCoord n m k (.inner (j+1) 0) := by
  rw [outer_zero n m k j hm,inner_zero n m k (j+1) hn hCos]
  have h := outer_to_next_inner (param m k) hk (stamp n) j
  rw [hw,add_zero] at h
  rw [h]

theorem grid_panels (n m : ℕ) (k : Fin 3 → ℕ) (hn : 0<n) (hn₂ : n≤28)
    (hm : 0<m) (hK : ∀ j, k j ≤ m) (hk : Triangle (param m k)) :
    Panels (gridSet n m k) (n/500) (param m k) (stamp n) := by
  have hCos := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (cos_lower hn₂))
  have hR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hθ₀ : 0 ≤ stamp n := by unfold stamp; positivity
  have hθ₁ : stamp n ≤ 8/5 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ n by positivity) (show (n:ℝ) ≤ 28 by exact_mod_cast hn₂) 2
    unfold stamp
    norm_num at h
    linarith
  have hβ₀ : 0 ≤ beta (stamp n) := by unfold beta; linarith [Real.pi_gt_three]
  have hβ₁ : beta (stamp n) ≤ Real.pi/6 := by unfold beta; linarith
  have hd₁ := inner_pos hn
  intro j
  let d := innerParts n
  let e := outerParts n m (k j)
  let w := stamp n*(1-param m k j)
  have hen : 0 ≤ w := by
    apply mul_nonneg hθ₀
    apply sub_nonneg.mpr
    unfold param
    rw [div_le_iff₀ hR,one_mul]
    exact_mod_cast hK j
  have hinc : (524:ℝ) ≤ (d:ℝ)*(n:ℝ) := by exact_mod_cast inner_round_up hn
  have henc : w ≤ (e:ℝ)*(n/500) := by
    have hMul : (n:ℝ)*((m:ℝ)-(k j:ℝ)) ≤ (e:ℝ)*(m:ℝ) := by
      rw [← Nat.cast_sub (hK j)]
      exact_mod_cast outer_round_up n m (k j) hm
    have hq : ((n:ℝ)*((m:ℝ)-(k j:ℝ)))/(m:ℝ) ≤ e :=
      (div_le_iff₀ hR).mpr hMul
    dsimp [w,param,stamp]
    have hh : ((n:ℝ)^2/500)*(1-(k j:ℝ)/m) =
       (((n:ℝ)*((m:ℝ)-(k j:ℝ)))/m)*(n/500) := by
      field_simp
    rw [hh]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  have hOuter₀ : exactCoord n m k (.outer j 0) ∈ gridSet n m k := by
    by_cases he : e = 0
    · have hw : w = 0 := le_antisymm (by simpa [he] using henc) hen
      rw [outer_collapsed n m k j hn hm hCos hk hw]
      exact in_inner n m k (j+1) 0 hd₁
    · exact in_outer n m k j 0 (Nat.pos_of_ne_zero he)
  constructor
  · refine ⟨d,hd₁,by linarith,?_,?_⟩
    · have ha : (524:ℝ)/500 ≤ (d:ℝ)*(n/500) := by linarith
      linarith [Real.pi_lt_d4]
    · intro i hi
      have hh : exactCoord n m k (.inner j i) ∈ gridSet n m k := by
        rcases lt_or_eq_of_le hi with hlt|hEq
        · exact in_inner n m k j i hlt
        · rw [hEq,inner_full n m k j hn hm hCos]
          exact hOuter₀
      simpa only [inner_mark n m k j i hn,mul_one] using hh
  · by_cases he : e = 0
    · have hw : w = 0 := le_antisymm (by simpa [he] using henc) hen
      refine ⟨1,by decide,hen,?_,?_⟩
      · change w ≤ _; rw [hw]; positivity
      · intro i _
        have hmatch := hOuter₀
        rw [outer_mark n m k j 0 hm] at hmatch
        simp only [Nat.cast_zero,zero_mul,add_zero] at hmatch
        simpa only [← show w = stamp n*(1-param m k j) from rfl,hw,
          zero_div,mul_zero,add_zero,zero_add] using hmatch
    · have hep : 0 < e := Nat.pos_of_ne_zero he
      refine ⟨e,hep,hen,henc,?_⟩
      intro i hi
      have hh : exactCoord n m k (.outer j i) ∈ gridSet n m k := by
        rcases lt_or_eq_of_le hi with hlt|hEq
        · exact in_outer n m k j i hlt
        · rw [hEq,outer_full n m k j hn hm hCos hk hep]
          exact in_inner n m k (j+1) 0 hd₁
      simpa only [outer_mark n m k j i hm,zero_add] using hh

end PlaneDiameter.UpperMarks
