import SparseMarkers.Readout

/-! The analytic counterexample has arbitrarily large vacant annuli and lower dimension zero. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

lemma sign_test {j : ℕ} {x y : E} (hx : Near j x) (hy : y ∈ K)
    (he : |q j x - q j y| ≤ 1) : Near j y := by
  rcases (isolated j).2 y hy with t|t
  · exact t
  have u := abs_sub (q j x) (q j x - q j y)
  rw [sub_sub_cancel] at u
  unfold Near at hx;unfold Far at t
  linarith [au j]

lemma in_ball {n j : ℕ} (ht : 2*r^(6*n+1) ≤ a j*R n j)
    {x z : E} (hx : x ∈ K) (hn : Near j x) (hz : z ∈ K)
    (he : eu (strip n x) z ≤ R n j) : eu (strip n x) z < 5*a j*R n j := by
  obtain ⟨y,hy,rfl,g⟩ := report n j hx hz he
  have hm := sign_test hn hy g
  have hu : |q j x-q j y| ≤ 2*a j := by
    unfold Near at hn hm
    linarith [abs_sub (q j x) (q j y)]
  have hdist : dist (strip n x) (strip n y) ≤ 2*a j*R n j := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,horizontal n j]
    refine ⟨?_,?_⟩
    · rw [mul_comm (2*a j)];exact mul_le_mul_of_nonneg_left hu (Rp _ _).le
    · rw [abs_le]
      constructor <;> linarith [strip_y n hx,strip_y n hy,mul_pos (ap j) (Rp n j)]
  linarith [mul_pos (ap j) (Rp n j), (eu_compare (strip n x) (strip n y)).2]

lemma choose_n (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, R n j < ε ∧ 2*r^(6*n+1) ≤ a j*R n j := by
  have hp := mul_pos (ap j) (mul_pos γp (wp j))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (lt_min hε (half_pos hp)) rl
  obtain ⟨e1,e2⟩ := lt_min_iff.mp hn
  refine ⟨n,by linarith [Ru n j,pw n],?_⟩
  have he := pm (show n+n ≤ 6*n+1 by omega)
  rw [pow_add r n n] at he
  have g := mul_le_mul_of_nonneg_left e2.le (pw n).le
  unfold R
  linarith

lemma outside (n j : ℕ) {x : E} (hx : x ∈ K) :
    R n j < eu (strip n x) 0 := by
  have g := (components (strip n x) 0).1.trans (eu_compare _ _).1
  simp only [Prod.fst_zero,sub_zero] at g
  linarith [pw n,strip_x n hx,le_abs_self (strip n x).1,Ru n j]

lemma annulus (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ z ∈ K, ∃ w ∈ K, ∃ R ρ : ℝ,
      0 < ρ ∧ ρ < R ∧ R < ε ∧ R < eu z w ∧ L * ρ < R ∧
      (∀ y ∈ K, eu z y ≤ R → eu z y < ρ) := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1/L by positivity) (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨n,he,ht⟩ := choose_n j ε hε
  obtain ⟨x,hx,hn⟩ := (isolated j).1
  have ha : 5*a j < 1 := by linarith [au j]
  have hb : L*(5*a j) < 1 := by
    have h := (lt_div_iff₀ hL).mp hj
    unfold a
    linarith [mul_pos (by positivity : (0:ℝ) < (1/2:ℝ)^j) hL]
  refine ⟨_,K_strip n hx,0,K_start,R n j,5*a j*R n j,?_,?_,he,outside n j hx,?_,
    fun _ hz hd => in_ball ht hx hn hz hd⟩
  · exact mul_pos (mul_pos (by norm_num) (ap j)) (Rp _ _)
  · simpa using mul_lt_mul_of_pos_right ha (Rp n j)
  · rw [←mul_assoc];simpa using mul_lt_mul_of_pos_right hb (Rp n j)

/-- The one-ball cover violates every proposed lower power law. -/
theorem lower_fails (s c ε : ℝ) (hs : 0 < s) (hc : 0 < c) (hε : 0 < ε) :
    ∃ z ∈ K, ∃ w ∈ K, ∃ R ρ : ℝ, 0 < ρ ∧ ρ < R ∧ R < ε ∧ R < eu z w ∧
    ∃ P : Finset E, (∀ x ∈ K, eu z x ≤ R → ∃ y ∈ P, eu y x < ρ) ∧
      (P.card : ℝ) < c * (R/ρ)^s := by
  let L := (1/c)^(s⁻¹)
  have hL : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨z,hz,w,hw,R,ρ,hρ,hlt,hc',hw',hr,h⟩ := annulus L ε hL hε
  refine ⟨z,hz,w,hw,R,ρ,hρ,hlt,hc',hw',{z},?_,?_⟩
  · exact fun x hx he => ⟨z,Finset.mem_singleton_self _,h x hx he⟩
  · have hd := Real.rpow_lt_rpow hL.le ((lt_div_iff₀ hρ).mpr hr) hs
    unfold L at hd
    rw [Real.rpow_inv_rpow (by positivity) hs.ne'] at hd
    simpa [mul_comm] using (div_lt_iff₀ hc).mp hd

/-- In particular, there is no uniform annulus constant. -/
theorem not_uniform (C ε : ℝ) (hc : 0 < C) (hε : 0 < ε) :
    ∃ z ∈ K, ∃ w ∈ K, ∃ R : ℝ, 0 < R ∧ R < ε ∧ R < eu z w ∧
      ∀ x ∈ K, eu z x ≤ R → eu z x < C * R := by
  obtain ⟨z,hz,w,hw,R,ρ,hρ,hlt,hr,he,hc',h⟩ := annulus C⁻¹ ε (by positivity) hε
  refine ⟨z,hz,w,hw,R,hρ.trans hlt,hr,he,?_⟩
  intro x hx ha
  exact (h x hx ha).trans ((inv_mul_lt_iff₀ hc).mp hc')
end

end SparseMarkers
