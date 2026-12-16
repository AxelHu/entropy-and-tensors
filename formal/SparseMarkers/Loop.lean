import SparseMarkers.Feedback

/-! Small residuals recur on the next primary branch. Large ones cannot cancel its offset. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

def Near (j : ℕ) (z : E) : Prop := |q j z| ≤ a j
def Far (j : ℕ) (z : E) : Prop := 1024 ≤ |q j z|
def Reserve (l : ℕ) (z : E) : Prop := r^(6*l+2) ≤ |Q z|

lemma res_eq (j : ℕ) : r^(6*k j+2) = 1024 * w j := by
  have g : w j = r^(6*k j+2) * r := pow_succ r _
  rw [g]
  dsimp [r];ring

lemma near_res {j : ℕ} {z : E} (hn : Near j z) : Reserve (k j) z := by
  have h := (abs_le.mp hn).1
  have e := mul_le_mul_of_nonneg_right (show -(1/16:ℝ) ≤ q j z by
    linarith [au j]) (wp j).le
  rw [qeq,wv] at e
  unfold Reserve; rw [res_eq]
  linarith [wp j,le_abs_self (Q z)]

lemma extreme_res {j : ℕ} {z : E} (hn : 2097152 ≤ |q j z|) : Reserve (k j) z := by
  have e := mul_le_mul_of_nonneg_right hn (wp j).le
  have h1 : |q j z| * w j = |q j z * w j| := by rw [abs_mul,abs_of_pos (wp _)]
  rw [h1,qeq,wv] at e
  have h := abs_sub (Q z) (v j)
  rw [abs_of_pos (vp j),wv] at h
  unfold Reserve;rw [res_eq]
  linarith [wp j]

lemma first_near {z : E} (hz : z ∈ K) (hs : |Q z| ≤ 2*r^9) :
    Near 0 (U (k 0) z) := by
  have he := T_initial z
  have g := abs_le.mp hs
  have h : |T 0 z| ≤ 1/8 := by
    norm_num [r,div_eq_mul_inv] at he g
    rw [abs_le];constructor <;> linarith
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 3
  have b := mul_le_of_le_one_right rp.le (xdist (K_sub hz) 0)
  refine (q_upper 0 z).trans ?_
  dsimp [r,a] at b ⊢
  linarith

lemma first_far {z : E} (hz : z ∈ K) (hs : Q z ≤ -(r^6/40)) :
    Far 0 (U (k 0) z) ∧ Reserve (k 0) (U (k 0) z) := by
  have he := (T_initial z).1
  have g : 25 ≤ T 0 z := by
    norm_num [r,div_eq_mul_inv] at he hs;linarith
  have h := q_lower 0 hz
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 25)
    (g.trans (le_abs_self _)) 3
  have hf : Far 0 (U (k 0) z) := by
    unfold Far;dsimp [r] at h;linarith
  refine ⟨hf,?_⟩
  have hn : 0 ≤ q 0 (U (k 0) z) := by
    have hp := div_nonneg (pow_nonneg (show 0 ≤ T 0 z by linarith) 3)
      (show 0 ≤ 1+((U (k 0) z).1-ξ 0)^2 by positivity)
    have e := (abs_le.mp (xdist (K_sub hz) 0)).1
    have hv := feedback 0 z
    have hr : -r ≤ r*(z.1-ξ 0) := by nlinarith [rp]
    have gg := le_total 0 (q 0 (U (k 0) z))
    rcases gg with h1|h1
    · exact h1
    · unfold Far at hf; rw [abs_of_nonpos h1] at hf
      linarith [rl]
  have e := mul_nonneg hn (wp 0).le
  rw [qeq,wv] at e
  unfold Reserve; rw [res_eq]
  linarith [wp 0,le_abs_self (Q (U (k 0) z))]

lemma primary_zero {z : E} (hz : z ∈ K) :
    (Near 0 (U (k 0) z) ∨ Far 0 (U (k 0) z)) ∧ Reserve (k 0) (U (k 0) z) := by
  rcases first_split hz with ha|ha
  · have he := first_near hz ha
    exact ⟨.inl he,near_res he⟩
  · have he := first_far hz ha
    exact ⟨.inr he.1,he.2⟩

lemma next_near {z : E} {j : ℕ} (hn : Near j z) (hx : |z.1-ξ 0| ≤ r^(k j)) :
    Near (j+1) (U (k (j+1)) z) := by
  have ha := ap j
  have ht := T_next j z
  have he := pma (j:=j) (n:=4*k (j+1)+5) (by have := kmin (j+1);omega)
  have g : |T (j+1) z| ≤ 2*a j := by
    rw [abs_le];constructor <;> linarith [abs_le.mp hn]
  have hv := pow_le_pow_left₀ (abs_nonneg _) g 3
  have hg := pow_le_pow_left₀ ha.le (au j) 2
  have h1 : (2*a j)^3 ≤ a j/4 := by
    nlinarith [mul_le_mul_of_nonneg_right hg ha.le]
  have h2 := mul_le_mul_of_nonneg_left hx rp.le
  rw [←pow_succ'] at h2
  have e := pma (j:=j) (n:=k j+1) (by have := kmin j;omega)
  refine (q_upper (j+1) z).trans ?_
  rw [asuc];linarith

lemma next_far {z : E} {j : ℕ} (hz : z ∈ K) (hf : Far j z) :
    Far (j+1) (U (k (j+1)) z) ∧ Reserve (k (j+1)) (U (k (j+1)) z) := by
  have ht := T_next j z
  have h : 512 ≤ |T (j+1) z| := by
    have he := abs_sub (T (j+1) z+q j z) (T (j+1) z)
    rw [add_sub_cancel_left,abs_of_nonneg ht.1] at he
    unfold Far at hf
    linarith [pu (4*k (j+1)+5)]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 512) h 3
  have he : 2097152 ≤ |q (j+1) (U (k (j+1)) z)| := by
    linarith [q_lower (j+1) hz,rl]
  exact ⟨by unfold Far;linarith,extreme_res he⟩
end

end SparseMarkers
