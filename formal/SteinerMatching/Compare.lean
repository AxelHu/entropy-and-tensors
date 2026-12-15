import SteinerMatching.Interval

/-! Cast the executable rational bounds without any floating-point assumptions. -/
noncomputable section
namespace SteinerMatching.Small
set_option maxHeartbeats 800000

lemma cmin_le (d : ℕ) : (cmin d : ℝ) ≤ factor d := by
  let b := 20000000000*d/(d+1)
  have hm : (Nat.sqrt b * Nat.sqrt b)*(d+1) ≤ 20000000000*d := by
    exact (Nat.mul_le_mul_right _ (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  have ht : ((Nat.sqrt b : ℝ)*(Nat.sqrt b : ℝ))*(d+1) ≤ 20000000000*(d:ℝ) := by
    exact_mod_cast hm
  unfold cmin
  push_cast
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < d+1)).2
  dsimp [b] at ht
  linarith only [ht]

lemma smax_bounds {k : ℕ} (hk : 6 ≤ k) : 0 < (smax k : ℝ) ∧ tri k ≤ (smax k : ℝ)^2 := by
  let b := 1200*(k-3)-1
  have h := Nat.lt_succ_sqrt b
  have ht : 1200*(k-3) ≤ (b.sqrt + 1)*(b.sqrt + 1) := by
    dsimp [b] at *
    omega
  have hm : 1200*((k:ℝ)-3) ≤ ((b.sqrt:ℝ)+1)*((b.sqrt:ℝ)+1) := by
    have hq : 1200*((↑(k-3) : ℝ)) ≤ ((b.sqrt:ℝ)+1)*((b.sqrt:ℝ)+1) := by exact_mod_cast ht
    rwa [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_ofNat] at hq
  unfold tri smax
  push_cast
  dsimp [b] at hm
  exact ⟨by positivity, by linarith only [hm]⟩

@[simp] lemma cast_p (d z : ℚ) : (p d z : ℝ) = bill d z := by
  unfold p bill
  push_cast
  rfl

@[simp] lemma cast_improve (k d l h b : ℚ) :
    (improve k d l h b : ℝ) = budget k d l h b := by
  unfold improve ell budget den radius p bill
  push_cast
  rfl

lemma ruled_out (K N : ℕ) (z W C : ℝ) (m : Case K N z W C)
    (l h b s D T : ℚ) (hl : 0 ≤ (l:ℝ)) (hz : (l:ℝ) ≤ z) (hh : z ≤ (h:ℝ))
    (hb : W ≤ (b:ℝ)) (hs : 0 < (s:ℝ)) (hj : tri K ≤ (s:ℝ)^2)
    (hD : (D:ℝ) ≤ floorD K N z) (hT : C ≤ (T:ℝ)) (r : ℕ) :
    check K N l h b s D T r ≠ true := by
  have base (b : ℚ) (hb : W ≤ (b:ℝ)) : check K N l h b s D T 0 ≠ true := by
    have hw := m.spread.trans hb
    have hm := m.elimB hD hT hh hb hs hj
    unfold fee tri at hm
    simp only [ne_eq, check, Bool.or_eq_true, decide_eq_true_eq]
    rintro (ha|ha)
    · have ha' := (Rat.cast_lt (K:=ℝ)).2 ha
      push_cast at ha'
      exact (not_lt_of_ge hw) ha'
    · have ha' := (Rat.cast_lt (K:=ℝ)).2 ha
      push_cast at ha'
      exact (not_lt_of_ge hm) ha'
  induction r generalizing b with
  | zero => exact base b hb
  | succ n ih =>
    rw [ne_eq, check, Bool.or_eq_true]
    refine not_or.mpr ⟨base b hb, ih _ ?_⟩
    rw [Rat.cast_min, cast_improve, Rat.cast_natCast, Rat.cast_natCast]
    exact m.update hl hz hh hb

lemma no_leaf {k d : ℕ} {z W C : ℝ} (hk : 6 ≤ k) (m : Case k d z W C)
    {l h : ℚ} (hl : 0 ≤ (l:ℝ)) (hz : (l:ℝ) ≤ z) (hh : z ≤ (h:ℝ)) (hu : (h:ℝ) ≤ 1) :
    leaf k d l h ≠ true := by
  have hE := m.elimE hz hh hu
  have hD := m.d_lower (cmin_le d) hz hh hu
  have hT := m.q_upper hz
  have ha := m.elimA hD hT hh
  have hW := m.upper hl hz
  obtain ⟨hs,hj⟩ := smax_bounds hk
  unfold leaf
  simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq]
  rintro ((ht|ht)|ht)
  · have hu' := (Rat.cast_lt (K:=ℝ)).2 ht
    push_cast [cast_p] at hu'
    exact (not_lt_of_ge hE) hu'
  · have hu' := (Rat.cast_lt (K:=ℝ)).2 ht
    push_cast [cast_p] at hu'
    exact (not_lt_of_ge ha) hu'
  · refine ruled_out k d z W C m l h _ (smax k) _ _ hl hz hh ?_ hs hj ?_ ?_ _ ht
    · push_cast [cast_p]
      unfold den at hW
      rw [show 9*(l:ℝ)/2 = 9/2*(l:ℝ) by ring]
      exact hW
    · push_cast [cast_p]
      exact hD
    · push_cast [cast_p]
      exact hT

end SteinerMatching.Small
