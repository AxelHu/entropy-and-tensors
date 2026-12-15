import PolygonStar.Concentric

/-! At equality every labelled point lies on the same regular
polygon about the comparison point. Positive cost is sufficient;
there is no prior injectivity hypothesis. -/
open Real Finset PlanarStar
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1250000
variable {n : ℕ}

theorem critical_shape (x : Fin n → Plane) (hn : 3 ≤ n)
    (he : Critical (fun _ => 1/(n:ℝ)) x (sharp n)) :
    ∃ r : ℝ, 0 < r ∧ ∃ (e : Fin n ≃ Fin n) (t : ℝ),
      ∀ i : Fin n, x (e i) = r • arrow (t+2*((i.val:ℝ)*(π/n))) := by
  have hn' : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  obtain ⟨P,hP,hθ,hM,hr⟩ := ledger (n:=n) _ x _ (by simp [hn'.ne']) he le_rfl
  have hu (i) : P.μ i = 1/(n:ℝ) := by rw [hP]
  have hp (i) : 0 < P.μ i := by rw [hu];positivity
  have hm (i) : P.m i ≤ sharp n := by
    by_cases h : n < 4
    · exact short_row P hu (by omega) h i
    have hz := P.exhaust hu (Fintype.card_fin n) (by omega) hM hr
    obtain ⟨e,t,ht⟩ := sorted P (Fintype.card_fin n) hn hu (by rw [cost_eq P hz];exact hM)
    exact (regular_cost P hn' hu ht i).le
  have hl (j) : sharp n*total P.μ x ≤ row P.μ x j := by
    rw [hP]
    exact (mul_le_of_le_one_right (sharp_pos hn).le he.small).trans (he.large j)
  obtain ⟨r,h₀,hx,hk⟩ := common_radius P x _ he.excess hp hθ hl hm he.nz
  have hg : sharp n ≤ gram chord P.x P.μ := by
    rw [uniform_gram]
    simp only [← hk,← sum_mul,P.tm,one_mul,le_refl]
  obtain ⟨e,t,ht⟩ := sorted P (Fintype.card_fin n) hn hu hg
  exact ⟨r,h₀,e,t,fun i => by rw [hx,ht i]⟩

theorem shape (x : Fin n → Plane) (hn : 3 ≤ n)
    (hp : 0 < ∑ j, ‖x j‖)
    (h : ∀ i, sharp n * ∑ j, ‖x j‖ ≤ ∑ j, ‖x j-x i‖) :
    ∃ r : ℝ, 0 < r ∧ ∃ (e : Fin n ≃ Fin n) (t : ℝ),
      ∀ i : Fin n, x (e i) = r • arrow (t+2*((i.val:ℝ)*(π/n))) := by
  have hn' : 0 < n := by omega
  let m := fun _ : Fin n => 1/(n:ℝ)
  have hm (i) : 0 < m i := by unfold m;positivity
  have ht : 0 < total m x := by
    unfold total m; rw [←mul_sum]; positivity
  have hb : ∀ y, ∃ j, row m y j ≤ sharp n*total m y := by
    intro y
    obtain ⟨j,hj⟩ := finite_gain (Fintype.card_fin n) (by omega : 2 ≤ n) y 0
    simp only [sub_zero] at hj
    refine ⟨j,?_⟩
    simp only [row,total,m,← mul_sum]
    rw [mul_left_comm (sharp n)]
    exact mul_le_mul_of_nonneg_left hj (hm j).le
  have hl (j) : sharp n ≤ row m ((total m x)⁻¹ • x) j := by
    rw [row_scale _ _ _ (by positivity),← div_eq_inv_mul,le_div_iff₀ ht]
    simp only [row,total,m,← mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h j) (hm j).le
  have hx : total m ((total m x)⁻¹ • x) ≤ 1 := by
    rw [total_scale _ _ (by positivity),inv_mul_cancel₀ ht.ne']
  obtain ⟨r,h₀,e,t,hg⟩ := critical_shape _ hn ⟨hm,hx,hl,hb,strict_gain hn⟩
  refine ⟨total m x *r,mul_pos ht h₀,e,t,fun i => ?_⟩
  have ho := congrArg (fun v : Plane => total m x • v) (hg i)
  simpa only [Pi.smul_apply,smul_smul,mul_inv_cancel₀ ht.ne',one_smul] using ho

end PolygonStar
