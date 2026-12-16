import PowerCrust.Metric3

/-! Vacant annuli of unbounded ratio and the failure of every positive lower covering exponent. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

lemma annulus (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ z ∈ K, ∃ w ∈ K, ∃ R ρ : ℝ,
      0 < ρ ∧ ρ < R ∧ R < ε ∧ R < eu z w ∧ L * ρ < R ∧
      (∀ y ∈ K, eu z y ≤ R → eu z y < ρ) := by
  have hk : 0 < 1/(32*(L+1)) := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (lt_min hε hk) pl
  obtain ⟨hen,hln⟩ := lt_min_iff.mp hn
  have hn1 := (lt_div_iff₀ (by positivity : 0 < 32*(L+1))).mp hln
  have hn2 : p^n < 1/16 := by nlinarith [pw n]
  obtain ⟨N,P,hnN,hP,hz0,hsize⟩ := align n
  let D := p^(3*N)
  have hD : 0 < D := pw _
  have hsmall : D ≤ p^n := pm (by omega)
  have hx := mul_lt_mul_of_pos_right hn1 hD
  have h0 := mul_pos (pw n) hD
  obtain ⟨w,hw,hfar⟩ := far (P 0)
  refine ⟨_,hP.maps K_start,w,hw,D/4,4*(p^n*D),by positivity,?_,?_,?_,?_,?_⟩
  · nlinarith
  · linarith
  · linarith
  · linarith
  intro y hy he
  have hd : dist y (P 0) ≤ D/4 := by
    rw [dist_comm]
    exact (eu_compare _ _).1.trans he
  have hc := components y (P 0)
  obtain ⟨z,hz,rfl⟩ := hP.unique y hy (lt_of_le_of_lt (hc.2.2.trans hd)
    (show D/4 < D by linarith))
  rcases hsize z hz with hs|hs
  · change dist (P z) (P 0) ≤ p^n * D at hs
    have h := (eu_compare (P 0) (P z)).2
    rw [dist_comm] at h
    linarith
  change D ≤ (P z).1 at hs
  change (P 0).1 ≤ p^n * D at hz0
  have hh := (le_abs_self _).trans (hc.1.trans hd)
  have ht := mul_lt_mul_of_pos_right hn2 hD
  linarith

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

end PowerCrust
