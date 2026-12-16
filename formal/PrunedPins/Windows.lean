import PrunedPins.Packets

/-! Rescaling a test to the variation of a quadratic on a real interval. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

noncomputable section

def cap (j N : ℕ) (c : ℝ) := Q (1+N+2^(j+1)) * (49*c+2)

theorem rescale (j N : ℕ) {c d : ℝ} (hd : 0 < d) (hu : d ≤ 49*c) :
    ∃ m ≥ N, task m = j ∧ 2 < Q m * d ∧ Q m * d ≤ cap j N c := by
  have hx : 1 ≤ 1 + 2/d := le_add_of_nonneg_right (by positivity)
  obtain ⟨n,h,g⟩ := exists_nat_pow_near hx b_gt
  change Q n ≤ 1 + 2/d at h
  change 1 + 2/d < Q (n+1) at g
  obtain ⟨m,p,q,t⟩ := syndetic j (n+1+N)
  refine ⟨m,by omega,t,?_,?_⟩
  · apply (div_lt_iff₀ hd).mp
    exact lt_of_lt_of_le (by linarith : 2/d < Q (n+1)) (qmono (by omega))
  · have hn : Q n * d ≤ 49*c+2 := by
      have e := mul_le_mul_of_nonneg_right h hd.le
      rw [add_mul,div_mul_cancel₀ _ hd.ne'] at e
      linarith
    refine le_trans (mul_le_mul_of_nonneg_right
      (qmono (show m ≤ 1+N+2^(j+1)+n by omega)) hd.le) ?_
    rw [qadd,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (qp _).le

def test (c h : ℝ) (m : ℕ) (x : ℝ) := Q m * (c*x^2 - h)

theorem middle (c h a w : ℝ) (m : ℕ) (b : Bool) (hw : 0 < w)
    (dg : 2 < Q m * (c*((a+w)^2-a^2))) :
    ∃ y ∈ Set.Ico a (a+w), ∀ x, |test c h m x-test c h m y| < 1/10 →
      Hits b (test c h m x) := by
  let f := test c h m
  let k : ℤ := ⌊f a⌋+1
  have hk : f a < k := by simp [k]
  have hk' : (k:ℝ) ≤ f a + 1 := by
    dsimp [k]; push_cast; linarith [Int.floor_le (f a)]
  have df : 2 < f (a+w)-f a := by dsimp [f,test]; linarith
  obtain ⟨bl,bu⟩ := band_bounds b
  let z : ℝ := k + (band b+1/2)/5
  have zl : f a < z := by dsimp [z];linarith
  have zu : z < f (a+w) := by dsimp [z];linarith
  have cf : Continuous f :=
    continuous_const.mul ((continuous_const.mul (continuous_id.pow 2)).sub continuous_const)
  obtain ⟨y,⟨yl,yu⟩,e⟩ := intermediate_value_Icc
    (show a ≤ a+w by linarith) cf.continuousOn (show z ∈ _ from ⟨zl.le,zu.le⟩)
  refine ⟨y,⟨yl,lt_of_le_of_ne yu (fun q => zu.ne (e.symm.trans (congrArg f q)))⟩,?_⟩
  intro x u
  change |f x-f y| < 1/10 at u
  rw [e,abs_lt] at u
  change Hits b (f x)
  refine ⟨k,?_⟩
  dsimp [z] at u
  constructor <;> linarith

theorem test_change {N m : ℕ} {c h a w x y : ℝ} (hn : 0 < (N:ℝ)) (hc : 0 < c)
    (ha : 0 ≤ a) (hw : 0 < w)
    (hx : x ∈ Set.Ico a (a+w)) (hy : y ∈ Set.Ico a (a+w))
    (hxy : |x-y| ≤ w/N)
    (hn' : 20 * (Q m * (c*((a+w)^2-a^2))) < N) :
    |test c h m x-test c h m y| < 1/10 := by
  obtain ⟨xl,xu⟩ := hx
  obtain ⟨yl,yu⟩ := hy
  have qm := qp m
  rw [show test c h m x-test c h m y = (Q m*c)*((x-y)*(x+y)) by
        dsimp [test];ring,abs_mul,abs_of_pos (mul_pos qm hc),abs_mul,
        abs_of_nonneg (show 0 ≤ x+y by linarith)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul hxy (show x+y ≤ 2*(2*a+w) by linarith)
      (by linarith) (by positivity)) (by positivity)) ?_
  rw [show Q m*c*(w/N*(2*(2*a+w))) = 2*(Q m*(c*((a+w)^2-a^2)))/N by
        field_simp;ring]
  rw [div_lt_iff₀ hn];linarith

def cell (a w : ℝ) (N i : ℕ) :=
  Set.Ico (a + i*(w/N)) (a + i*(w/N) + w/N)

theorem select_cell {a w y : ℝ} {N : ℕ} (hn : 0 < (N:ℝ)) (hw : 0 < w)
    (hy : y ∈ Set.Ico a (a+w)) : ∃ i < N, y ∈ cell a w N i := by
  obtain ⟨u,v⟩ := hy
  have hp := div_pos hw hn
  let t := (y-a)/(w/N)
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  refine ⟨⌊t⌋₊,(Nat.floor_lt ht).mpr ?_,?_,?_⟩
  · apply (div_lt_iff₀ hp).mpr
    rw [mul_div_cancel₀ _ hn.ne'];linarith
  · have g : (⌊t⌋₊:ℝ) * (w/N) ≤ y-a := (le_div_iff₀ hp).mp (Nat.floor_le ht)
    linarith
  · have g : y-a < ((⌊t⌋₊:ℝ)+1) * (w/N) := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one t)
    linarith

theorem cell_sub {a w : ℝ} {N i : ℕ} (hw : 0 < w) (hi : i < N) :
    cell a w N i ⊆ Set.Ico a (a+w) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  have u := mul_le_mul_of_nonneg_right hi' (div_pos hw hn).le
  rw [mul_div_cancel₀ _ hn.ne'] at u
  rintro x ⟨xl,xu⟩
  exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) xl,by linarith⟩
end

end PrunedPins
