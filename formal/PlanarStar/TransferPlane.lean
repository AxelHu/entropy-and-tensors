import PlanarStar.Upper
import PlanarStar.Regular

open Real Finset Metric Module
noncomputable section
namespace PlanarStar
open StarRatio (cost)
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def identify (hd : finrank ℝ E = 2) : E ≃ₗᵢ[ℝ] Plane :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr

theorem planar_gain (hd : finrank ℝ E = 2) (x : ι → E)
    (m : ι → ℝ) (y : E) (hm : ∀ i,0 < m i) :
    ∃ j, cost x m (x j) ≤ (C-(∑ i,((∑ j,m j)⁻¹ * m i)^2)^2/20000) * cost x m y := by
  let e := (Fintype.equivFin ι).symm
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨e.symm (Classical.arbitrary ι)⟩
  let w := identify hd
  have hg (v : E) :
      cost (fun i => w (x (e i))) (fun i => m (e i)) (w v) = cost x m v := by
    simp only [cost,← map_sub,w.norm_map]
    exact e.sum_comp (fun i => m i*‖x i-v‖)
  obtain ⟨j,hj⟩ := plane_gain (fun i => w (x (e i))) (fun i => m (e i))
    (w y) (fun i => hm _)
  unfold penalized deficit concentration at hj
  rw [hg,hg,e.sum_comp m,e.sum_comp (fun i => ((∑ j,m j)⁻¹ * m i)^2)] at hj
  exact ⟨_,hj⟩

lemma concentration_card (m : ι → ℝ) (hm : ∀ i,0 < m i) :
    (1:ℝ) / Fintype.card ι ≤ ∑ i,((∑ j,m j)⁻¹ * m i)^2 := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n; positivity
  let u (i : ι) := (∑ j,m j)⁻¹ * m i
  have ht : ∑ i, u i = 1 := by
    unfold u
    rw [←mul_sum]
    exact inv_mul_cancel₀ (sum_pos (fun i _ => hm i) univ_nonempty).ne'
  have hs : 0 ≤ ∑ i, (u i-1/n)^2 := sum_nonneg fun i _ => sq_nonneg _
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,ht,sum_const,
    card_univ,nsmul_eq_mul] at hs
  rw [show (Fintype.card ι : ℝ) * (1/n)^2 = 1/n by change n * (1/n)^2 = _;field_simp] at hs
  change 1/n ≤ ∑ i,(u i)^2
  linarith

theorem planar_finite (hd : finrank ℝ E = 2) (x : ι → E)
    (m : ι → ℝ) (y : E) (hm : ∀ i,0 < m i) :
    ∃ j, cost x m (x j) ≤ (C-1/(20000*(Fintype.card ι:ℝ)^2)) * cost x m y := by
  obtain ⟨j,hj⟩ := planar_gain hd x m y hm
  refine ⟨j,hj.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _)
    (sum_nonneg fun i _ => mul_nonneg (hm i).le (norm_nonneg _)))⟩
  rw [mul_comm (20000:ℝ),←div_div,←one_pow 2,←div_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (concentration_card m hm) _) (by norm_num)

theorem planar_upper (hd : finrank ℝ E = 2) (x : ι → E)
    (m : ι → ℝ) (y : E) (hm : ∀ i,0 < m i) :
    ∃ j, cost x m (x j) ≤ C * cost x m y := by
  let e := (Fintype.equivFin ι).symm
  haveI : Nonempty (Fin (Fintype.card ι)) := ⟨e.symm (Classical.arbitrary ι)⟩
  let w := identify hd
  have hg (v : E) :
      cost (fun i => w (x (e i))) (fun i => m (e i)) (w v) = cost x m v := by
    simp only [cost,← map_sub,w.norm_map]
    exact e.sum_comp (fun i => m i*‖x i-v‖)
  obtain ⟨j,hj⟩ := plane_upper (fun i => w (x (e i))) (fun i => m (e i))
    (w y) (fun i => hm _)
  rw [hg,hg] at hj
  exact ⟨_,hj⟩

theorem polygon (hd : finrank ℝ E = 2) {n : ℕ} (hn : 0 < n) :
    ∃ x : Fin n → E, Function.Injective x ∧ (∀ j, ‖x j‖ = 1) ∧
      ∀ i, (∑ j, ‖x j-x i‖) = 2*cot (π/(2*n)) := by
  let h := (identify hd).symm
  refine ⟨fun i => h (regular n i),h.injective.comp (regular_inj n),?_,?_⟩
  · intro j; rw [h.norm_map];exact norm_arrow _
  intro i
  simpa only [← map_sub,h.norm_map] using regular_length hn i

theorem planar_lower (hd : finrank ℝ E = 2) {c : ℝ} (hc : c < C) :
    ∃ n : ℕ, 1 < n ∧ ∃ x : Fin n → E, Function.Injective x ∧
      0 < ∑ j, ‖x j‖ ∧ ∀ i, c*(∑ j, ‖x j‖) < ∑ j, ‖x j-x i‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (2/(C-c)))
  have h₁ : 1 < n := by exact_mod_cast (max_lt_iff.mp hn).1
  have hn' : 0 < n := by omega
  have h₂ := (div_lt_iff₀ (sub_pos.mpr hc)).mp (max_lt_iff.mp hn).2
  obtain ⟨x,hx,hu,hl⟩ := polygon hd hn'
  have he : (∑ j, ‖x j‖) = n := by simp [hu]
  refine ⟨n,h₁,x,hx,by rw [he];positivity,fun i => ?_⟩
  rw [he,hl]
  linarith [cot_lower hn']

theorem planar_constant (hd : finrank ℝ E = 2) (c : ℝ) :
    (∀ n : ℕ, 1 < n → ∀ x : Fin n → E, Function.Injective x →
      ∀ y : E, ∃ i, ∑ j, ‖x j-x i‖ ≤ c * ∑ j, ‖x j-y‖) ↔ 4 / π ≤ c := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨n,hn,x,hx,_,he⟩ := planar_lower hd hc
    obtain ⟨i,hi⟩ := h n hn x hx 0
    simp only [sub_zero] at hi
    exact (he i).not_ge hi
  · intro hc n hn x _ y
    haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    obtain ⟨i,hi⟩ := planar_upper hd x (fun _ => 1) y (fun _ => one_pos)
    simp only [cost,one_mul] at hi
    exact ⟨i,hi.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => norm_nonneg _))⟩

end PlanarStar
