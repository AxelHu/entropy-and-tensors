import PlanarStar.Vectors

/-! Sharpness is witnessed by ordinary regular polygons, without
weights, repeated points or a limiting class of centres. -/
open Real Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 950000

def regular (n : ℕ) (i : Fin n) := arrow (2*((i.val:ℝ)*(π/n)))

lemma regular_inj (n : ℕ) : Function.Injective (regular n) := by
  have he (i j : Fin n) (h : i < j) : regular n j ≠ regular n i := by
    have hi : (i.val:ℝ) < j.val := by exact_mod_cast h
    have hj : (j.val:ℝ) < n := by exact_mod_cast j.isLt
    have hn : (0:ℝ) < n := (Nat.cast_nonneg _).trans_lt hj
    let t := π/(n:ℝ)
    have ht : 0 < t := by unfold t;positivity
    have hz : (n:ℝ)*t=π := by unfold t;field_simp
    have hs := sin_pos_of_pos_of_lt_pi
      (sub_pos.mpr (mul_lt_mul_of_pos_right hi ht))
      (by linarith [mul_lt_mul_of_pos_right hj ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) ht.le])
    intro e
    have hq : ‖regular n j-regular n i‖ = 0 := by simp [e]
    change ‖arrow (2*(j.val*t))-arrow (2*(i.val*t))‖=0 at hq
    rw [dist_arrow,chord,show (2*(j.val*t)-2*(i.val*t))/2=j.val*t-i.val*t by ring,
      abs_of_pos hs] at hq
    linarith
  intro i j h
  exact le_antisymm (not_lt.mp (fun e => he j i e h))
    (not_lt.mp (fun e => he i j e h.symm))

lemma cyclic_sum (n k : ℕ) (t : ℝ) (ht : (n:ℝ)*t=π) :
    (∑ j ∈ range n, 2*|sin ((j:ℝ)*t-(k:ℝ)*t)|) =
    ∑ j ∈ range n, 2*|sin ((j:ℝ)*t)| := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f (j : ℕ) := 2*|sin ((j:ℝ)*t-((k+1:ℕ):ℝ)*t)|
    have hf (j : ℕ) : f (j+1) = 2*|sin ((j:ℝ)*t-(k:ℝ)*t)| := by
      unfold f;congr 3;push_cast;ring
    have he : f n=f 0 := by
      unfold f
      rw [ht,sin_pi_sub,Nat.cast_zero,zero_mul,zero_sub,sin_neg,abs_neg]
    have hs := sum_range_sub' f n
    simp only [sum_sub_distrib,hf,he,sub_self,sub_eq_zero] at hs
    exact hs.trans ih

lemma regular_length {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (∑ j, ‖regular n j-regular n i‖) = 2*cot (π/(2*n)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  let t := π/(n:ℝ)
  have ht : 0 < t := by unfold t;positivity
  have hz : (n:ℝ)*t=π := by unfold t;field_simp
  have hl : t ≤ π := by
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hh ht.le]
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith) (by linarith)
  have hf (j : Fin n) :
      ‖regular n j-regular n i‖ = 2*|sin ((j.val:ℝ)*t-(i.val:ℝ)*t)| := by
    change ‖arrow (2*(j.val*t))-arrow (2*(i.val*t))‖=_
    rw [dist_arrow,chord,show (2*(j.val*t)-2*(i.val*t))/2=j.val*t-i.val*t by ring]
  simp only [hf]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 2*|sin (j*t-i.val*t)|),
      cyclic_sum n _ t hz,show π/(2*n)=t/2 by unfold t;ring,cot_eq_cos_div_sin,←mul_div_assoc,
      eq_div_iff hs.ne',sum_mul]
  let g (j : ℕ) := cos ((j:ℝ)*t-t/2)
  have he (j : ℕ) (hj : j ∈ range n) :
      2*|sin (j*t)| * sin (t/2) = g j-g (j+1) := by
    have h : (j:ℝ) < n := by exact_mod_cast mem_range.mp hj
    have hn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ (j:ℝ)*t by positivity)
      (by linarith [mul_lt_mul_of_pos_right h ht])
    unfold g
    rw [abs_of_nonneg hn,two_mul_sin_mul_sin,Nat.cast_add,Nat.cast_one,
      show (j+1:ℝ)*t-t/2=j*t+t/2 by ring]
  rw [sum_congr rfl he,sum_range_sub']
  simp only [g,hz,Nat.cast_zero,zero_mul,zero_sub,cos_neg,cos_pi_sub]
  ring

lemma cot_lower {n : ℕ} (hn : 0 < n) :
    C*(n:ℝ)-2 ≤ 2*cot (π/(2*n)) := by
  let t := π/(2*(n:ℝ))
  have ht : 0 < t := by unfold t;positivity
  have hcpu : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht' : t ≤ π/2 := by
    unfold t;rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pi_pos]
  have hp := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith,ht'⟩)
  have hh : 1-t ≤ cos t := by
    have h := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t/2 by linarith) (by linarith)
    have he := cos_two_mul' (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at he
    nlinarith [sin_sq_add_cos_sq (t/2),sin_le (show 0≤t/2 by linarith),sin_le_one (t/2)]
  have he : C*(n:ℝ)*t=2 := by unfold C t;field_simp;ring
  change _ ≤ 2*cot t
  rw [cot_eq_cos_div_sin,← mul_div_assoc,le_div_iff₀ hp]
  rcases le_total (C*(n:ℝ)-2) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hp.le).trans (by positivity)
  linarith [mul_le_mul_of_nonneg_left (sin_le ht.le) h]

end PlanarStar
