import SparseMarkers.Markers

/-! The primary digit reads the previous centre; its companion has a tiny remainder. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

def Δ (l : ℕ) : ℝ := r-ξ l
def d : ℝ := (1-r)*r
def γ : ℝ := r^4
def v (j : ℕ) : ℝ := d*r^(6*k j)
def w (j : ℕ) : ℝ := r^(6*k j+3)
def a (j : ℕ) : ℝ := (1/2:ℝ)^j/16

lemma γp : 0 < γ := pw _
lemma dp : 0 < d := mul_pos (sub_pos.mpr rl) rp
lemma vp (j : ℕ) : 0 < v j := mul_pos dp (pw _)
lemma wp (j : ℕ) : 0 < w j := pw _
lemma ap (j : ℕ) : 0 < a j := by unfold a; positivity
lemma au (j : ℕ) : a j ≤ 1/16 := by
  unfold a; exact div_le_div_of_nonneg_right
    (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
lemma asuc (j : ℕ) : a (j+1) = a j/2 := by unfold a; rw [pow_succ]; ring

lemma pma {n j : ℕ} (hn : j+1 ≤ n) : r^n ≤ a j/8 := by
  have h := pow_le_pow_left₀ rp.le (show r ≤ 1/2 by norm_num [r]) j
  refine (pm hn).trans ?_
  rw [pow_succ]
  unfold a
  have ht := mul_le_mul_of_nonneg_right h rp.le
  refine ht.trans ?_
  have hp : (0:ℝ) ≤ (1/2:ℝ)^j := by positivity
  dsimp [r]; linarith

lemma wv (j : ℕ) : v j = 1047552 * w j := by
  unfold w v d
  rw [pow_add]
  generalize r^(6*k j) = c
  dsimp [r]
  ring

lemma w_s (j : ℕ) : w j * γ = r^(k (j+1)+1) := by
  unfold w γ
  rw [← pow_add,ks]

lemma v_bound (j : ℕ) :
    r^(6*k j+1)/2 ≤ v j ∧ v j ≤ r^(6*k j+1) := by
  unfold v d
  rw [pow_succ]
  have h := pw (6*k j)
  generalize r^(6*k j) = c at *
  dsimp [r]
  constructor <;> linarith

lemma pow_shift (n m : ℕ) : r^(n+m) = r^n*r^m := pow_add r n m

lemma del_eq {l : ℕ} (hl : Mark l) :
    Δ l = r*deficit (l+1) := by
  unfold Δ ξ
  rw [deficit_rec l,bit_one hl]
  ring

lemma del_nonneg {l : ℕ} (hl : Mark l) : 0 ≤ Δ l := by
  rw [del_eq hl]
  exact mul_nonneg rp.le (deficit_bounds _).1

lemma del_gap {l u : ℕ} (hl : Mark l) (hu : l < u)
    (hz : ∀ a, l < a → a < u → ¬ Mark a) :
    Δ l = r^(u-l)*deficit u ∧ Δ l ≤ r^(u-l) := by
  have h : Δ l = r^(u-l)*deficit u := by
    rw [del_eq hl, gap_aux (l+1) (u-l-1) (by
      intro a ha hb; exact hz a (by omega) (by omega)),
      show l+1+(u-l-1)=u by omega,← mul_assoc,← pow_succ',
      show u-l-1+1=u-l by omega]
  exact ⟨h,by rw [h];exact mul_le_of_le_one_right (pw _).le (deficit_bounds _).2⟩

lemma del_zero : Δ (k 0) ≤ r^56 := by
  refine (del_gap (mk 0) (u:=66) (by decide) ?_).2
  intro i hi hj hm
  rcases mark_start hm with h|h <;> rw [k0] at hi <;> omega

lemma del_helper (j : ℕ) :
    Δ (h (j+1)) ≤ r^(4*k (j+1)+7) := by
  have e : k (j+1+1)-h (j+1) = 4*k (j+1)+7 := by
    rw [ks (j+1)]
    unfold h
    have := kmin (j+1)
    omega
  rw [← e]
  refine (del_gap (mh j) (hk _) ?_).2
  intro i hi hj hm
  have := mark_zones hm (j+1)
  omega

lemma del_main (j : ℕ) :
    0 ≤ Δ (k (j+1))-γ*v j ∧ Δ (k (j+1))-γ*v j ≤ r^(5*k (j+1)+6) := by
  have hu := kmin (j+1)
  have e1 : h (j+1)-k (j+1) = 6*k j+5 := by unfold h;rw [ks];omega
  have ht := (del_gap (mk (j+1)) (kh (j+1)) (by
    intro i hi hj hm
    have := mark_same hm hi.le hj.le
    omega)).1
  have h2 : deficit (h (j+1)) = 1-r+Δ (h (j+1)) := by
    rw [deficit_rec,bit_one (mh j),del_eq (mh j)]
    ring
  rw [ht,h2,e1]
  have e : r^(6*k j+5)*(1-r) = γ*v j := by
    rw [pow_add]
    unfold γ v d
    ring
  rw [mul_add,e,add_sub_cancel_left]
  refine ⟨mul_nonneg (pw _).le (del_nonneg (mh j)),
    (mul_le_mul_of_nonneg_left (del_helper j) (pw _).le).trans ?_⟩
  rw [← pow_add]
  exact pm (by rw [ks];omega)
end

end SparseMarkers
