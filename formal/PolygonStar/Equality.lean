import PolygonStar.Rigid

open Real Finset Module PlanarStar
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- A metric characterization, so the choice of basis and orientation
used to run the proof does not occur in the conclusion. -/
theorem rigidity (hd : finrank ℝ E = 2) (hn : 3 ≤ n) (x : Fin n → E) (y : E)
    (hp : 0 < ∑ j, dist (x j) y) :
    (∀ i, 2/(n:ℝ)*cot (π/(2*n)) * ∑ j, dist (x j) y ≤ ∑ j, dist (x j) (x i)) ↔
    ∃ r : ℝ, 0 < r ∧ ∃ e : Fin n ≃ Fin n,
      (∀ i,dist (x (e i)) y = r) ∧
      ∀ i j,dist (x (e i)) (x (e j)) =
        2*r*|sin (((i.val:ℝ)-j.val)*π/n)| := by
  have hn' : 0 < n := by omega
  have he (i j : Fin n) : ‖regular n i - regular n j‖ =
      2*|sin (((i.val:ℝ)-j.val)*π/n)| := by
    rw [regular,regular,dist_arrow,chord,
      show (2*((i.val:ℝ)*(π/n))-2*((j.val:ℝ)*(π/n)))/2 = (i.val-j.val:ℝ)*π/n by ring]
  rw [← cot_value hn']
  constructor
  · intro h
    let w := identify hd
    let u := fun i => w (x i-y)
    have hm (i) : ‖u i‖ = dist (x i) y := by rw [dist_eq_norm];exact w.norm_map _
    have hs (i j) : ‖u i-u j‖ = dist (x i) (x j) := by
      simp only [u,← map_sub,w.norm_map,sub_sub_sub_cancel_right,dist_eq_norm]
    obtain ⟨r,h₀,e,t,hg⟩ := shape u hn (by simpa only [hm] using hp)
      (fun i => by simpa only [hs,hm] using h i)
    refine ⟨r,h₀,e,fun i => ?_,fun i j => ?_⟩
    · rw [← hm,hg,norm_smul,norm_arrow,Real.norm_of_nonneg h₀.le,mul_one]
    rw [← hs,hg,hg,← smul_sub,norm_smul,Real.norm_of_nonneg h₀.le,dist_arrow,chord,
      show (t+2*((i.val:ℝ)*(π/n))-(t+2*((j.val:ℝ)*(π/n))))/2 = (i.val-j.val:ℝ)*π/n by ring]
    ring
  · rintro ⟨r,_,e,h₀,hg⟩ i
    obtain ⟨j,rfl⟩ := e.surjective i
    have hf (k) : dist (x (e k)) (x (e j)) = r*‖regular n k - regular n j‖ := by
      rw [hg,he];ring
    rw [← e.sum_comp (fun k => dist (x k) y),← e.sum_comp (fun k => dist (x k) (x (e j)))]
    simp only [hf,h₀,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
      regular_length hn',← sharp_cot hn']
    exact le_of_eq (by ring)

end PolygonStar
