import SlopeClouds.Separation

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {v u : ℝ} {p j : ℕ}

lemma packet_fine (hp : 3 ≤ p) (hj : apt v p j) (hu : 0 < u)
    (h : 2*u ≤ q (7*p)) :
    (4:ℝ)^p * (q (6*p)/u) ≤
      (192*(N (imageAt v ∩ closedBall (center v p j) (q (6*p))) u:ℝ))^2 := by
  have hq := q_pos (7*p)
  obtain ⟨m,hm,hm'⟩ := outer_scale (r:=2*u/q (7*p)) (by positivity)
    ((div_le_one hq).mpr h)
  have h₀ : 2*u ≤ q (7*p)*q m := by rw [mul_comm (q _)]; exact (div_le_iff₀ hq).mp hm
  have h₁ := pack_N hu (sample v p j m) (sample_mem hp hj)
    (fun a b e => h₀.trans_lt (sample_sep hj a b e))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h₁
  push_cast at h₁
  have hh : q (7*p)/u ≤ 8 * (4:ℝ)^m := by
    rw [div_le_iff₀ hu]
    have ha : q m * q (7*p) < 8*u := by
      rw [← lt_div_iff₀ hq]
      linarith [show 4*(2*u/q (7*p))=8*u/q (7*p) by ring]
    have hb := mul_lt_mul_of_pos_left ha (show (0:ℝ)<4^m by positivity)
    linarith [show (4:ℝ)^m * (q m * q (7*p)) = q (7*p) by
      rw [←mul_assoc,mul_comm ((4:ℝ)^m),q_mul,one_mul]]
  refine le_trans ?_ (pow_le_pow_left₀
    (by positivity : (0:ℝ) ≤ 192*((number p:ℝ)*2^m))
    (mul_le_mul_of_nonneg_left h₁ (by norm_num)) 2)
  rw [← aspect,mul_div_assoc,←number_eq hp]
  have x := mul_le_mul_of_nonneg_left hh (sq_nonneg (number p:ℝ))
  rw [show (4:ℝ)^m = (2^m:ℝ)^2 by
    rw [← pow_mul,mul_comm,pow_mul];norm_num] at x
  nlinarith [sq_nonneg ((number p:ℝ)*2^m)]

end SlopeClouds
