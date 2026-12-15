import PolygonStar.Upper
import PlanarStar.TransferPlane

/-! Dumitrescu–Tóth–Xu, Conjecture 1: the sharp planar value at fixed n. -/
open Real Finset Module PlanarStar
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 850000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

lemma cot_value (hn : 0 < n) : sharp n = 2/(n:ℝ)*cot (π/(2*n)) := by
  have hp : (n:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  rw [sharp_cot hn,← mul_assoc,mul_div_cancel₀ _ hp]

theorem finite_all (hd : finrank ℝ E = 2) (hn : 2 ≤ n) (x : Fin n → E) (y : E) :
    ∃ i, ∑ j, dist (x j) (x i) ≤ sharp n * ∑ j, dist (x j) y := by
  let w := identify hd
  obtain ⟨i,hi⟩ := finite_gain (Fintype.card_fin n) hn (fun i => w (x i)) (w y)
  refine ⟨i,?_⟩
  simpa only [dist_eq_norm,← map_sub,w.norm_map] using hi

theorem optimal (hd : finrank ℝ E = 2) (hn : 2 ≤ n) (c : ℝ) :
    (∀ x : Fin n → E, Function.Injective x → ∀ y : E,
      ∃ i, ∑ j, dist (x j) (x i) ≤ c * ∑ j, dist (x j) y) ↔
    2/(n:ℝ)*cot (π/(2*n)) ≤ c := by
  have hn' : 0 < n := by omega
  rw [← cot_value hn']
  constructor
  · intro h
    obtain ⟨x,hx,hu,hl⟩ := polygon hd hn'
    obtain ⟨i,hi⟩ := h x hx 0
    simp only [dist_eq_norm,sub_zero,hu,hl,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← sharp_cot hn'] at hi
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    exact hi.trans_eq (mul_comm _ _)
  · intro hc x _ y
    obtain ⟨i,hi⟩ := finite_all hd hn x y
    exact ⟨i,hi.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => dist_nonneg))⟩

end PolygonStar
