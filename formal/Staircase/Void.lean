import Staircase.Euclid

/-! Explicit vacant Euclidean annuli, at arbitrarily small scales and with a linear gap in log scale. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section

lemma far (z : E) : ∃ w ∈ K, 1/8 ≤ eu z w := by
  have hg := square_gap origin_mem origin_mem
  let p := F (0,1)
  let q := G (0,1)
  have h : 1/4 ≤ dist p q :=
    calc
      _ ≤ q.1-p.1 := hg
      _ ≤ |p.1-q.1| := by rw [abs_sub_comm];exact le_abs_self _
      _ ≤ dist p q := (components p q).1
  have ht := dist_triangle p z q
  rw [dist_comm p z] at ht
  by_cases hp : 1/8 ≤ eu z p
  · exact ⟨p,K_left K_start,hp⟩
  exact ⟨q,K_right K_start,by linarith [(eu_compare z p).1,(eu_compare z q).1]⟩

lemma crater_eu (n : ℕ) : ∃ z ∈ K, ∀ w ∈ K,
    eu z w ≤ outer n / 2 → eu z w < 4 * inner n := by
  obtain ⟨z,hz,h⟩ := crater n
  refine ⟨z,hz,?_⟩
  intro w hw hd
  have he := eu_compare z w
  have ht := h w hw (by linarith [outer_pos n])
  linarith [inner_pos n]

lemma annulus (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ z ∈ K, ∃ w ∈ K, ∃ R ρ : ℝ,
      0 < ρ ∧ ρ < R ∧ R < ε ∧ R < eu z w ∧ L * ρ < R ∧
      (∀ y ∈ K, eu z y ≤ R → eu z y < ρ) := by
  have hk : 0 < 1/(1024*(L+1)) := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (lt_min hε hk) r_lt
  obtain ⟨z,hz,h⟩ := crater_eu n
  obtain ⟨w,hw,he⟩ := far z
  have hp := pow_pos r_pos n
  have hb := pow_pos b_pos n
  have hbr : b^n ≤ r^n := pow_le_pow_left₀ b_pos.le (by norm_num [b,r]) n
  have hcap : r^n ≤ 1 := pow_le_one₀ r_pos.le r_lt.le
  have hs : (L+1)*(4*inner n) < outer n / 2 := by
    have a := (lt_div_iff₀ (by positivity : 0 < 1024*(L+1))).mp (lt_min_iff.mp hn).2
    have t := mul_lt_mul_of_pos_right a hb
    unfold inner outer
    rw [mul_pow]
    linarith
  have hh : outer n/2 < ε := by
    unfold outer
    linarith [(lt_min_iff.mp hn).1]
  have hg : outer n/2 < eu z w := by
    unfold outer
    linarith
  have hi := inner_pos n
  refine ⟨z,hz,w,hw,outer n/2,4*inner n,by positivity,?_,hh,hg,?_,h⟩
  · nlinarith
  · linarith
end

end Staircase
