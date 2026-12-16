import SparseMarkers.Exits

/-! Normalized residuals obey a cubic recurrence, up to an explicitly bounded error. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

def q (j : ℕ) (z : E) := (Q z - v j)/w j
def T (j : ℕ) (z : E) := (Δ (k j)-γ*Q z)/r^(k j+1)

lemma qeq (j : ℕ) (z : E) : q j z*w j = Q z - v j :=
  div_mul_cancel₀ _ (wp _).ne'

lemma Uxt (j : ℕ) (z : E) : (U (k j) z).1-ξ 0 = r^(2*k j+1)*T j z := by
  rw [Ux,show 2*k j+1=k j+(k j+1) by omega,pow_add]
  unfold T
  rw [mul_assoc,mul_div_cancel₀ _ (pw _).ne']

lemma Teq (j : ℕ) (z : E) :
    (T (j+1) z+q j z)*r^(k (j+1)+1) = Δ (k (j+1))-γ*v j := by
  rw [add_mul]
  unfold T
  rw [div_mul_cancel₀ _ (pw _).ne',←w_s,←mul_assoc,qeq]
  ring

lemma T_next (j : ℕ) (z : E) :
    0 ≤ T (j+1) z+q j z ∧ T (j+1) z+q j z ≤ r^(4*k (j+1)+5) := by
  obtain ⟨a,b⟩ := del_main j
  rw [←Teq j z] at a b
  constructor
  · exact nonneg_of_mul_nonneg_left a (pw _)
  · apply le_of_mul_le_mul_right _ (pw (k (j+1)+1))
    rw [←pow_add]; exact b.trans (pm (by omega))

lemma T_initial (z : E) :
    0 ≤ T 0 z+Q z/r^7 ∧ T 0 z+Q z/r^7 ≤ r^45 := by
  have h : (T 0 z+Q z/r^7)*r^11 = Δ (k 0) := by
    unfold T;rw [k0];dsimp [γ,r];ring
  constructor
  · apply nonneg_of_mul_nonneg_left _ (pw 11); rw [h]; exact del_nonneg (mk _)
  · apply le_of_mul_le_mul_right _ (pw 11);rw [h,←pow_add]; exact del_zero

lemma feedback (j : ℕ) (z : E) :
    q j (U (k j) z) =
      (T j z)^3/(1+((U (k j) z).1-ξ 0)^2)+r*(z.1-ξ 0) := by
  apply mul_right_cancel₀ (wp j).ne'
  rw [qeq]; unfold Q φ; rw [Uy]
  have e : ((U (k j) z).1-ξ 0)^3 = w j*(T j z)^3 := by
    rw [Uxt,mul_pow,cube_power,show 3*(2*k j+1)=6*k j+3 by omega]
    rfl
  rw [e]
  unfold w v γ
  rw [pow_add r (6*k j) 3]
  ring

lemma q_upper (j : ℕ) (z : E) :
    |q j (U (k j) z)| ≤ |T j z|^3+r*|z.1-ξ 0| := by
  rw [feedback]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos rp,abs_div,abs_pow,abs_of_pos (by positivity :
    0 < 1+((U (k j) z).1-ξ 0)^2)]
  apply add_le_add_left
  exact div_le_self (by positivity) (by linarith [sq_nonneg ((U (k j) z).1-ξ 0)])

lemma q_lower (j : ℕ) {z : E} (hz : z ∈ K) :
    |T j z|^3/2 - r ≤ |q j (U (k j) z)| := by
  have e := abs_sub (q j (U (k j) z)) (r*(z.1-ξ 0))
  rw [show q j (U (k j) z) - r*(z.1-ξ 0) = (T j z)^3/
    (1+((U (k j) z).1-ξ 0)^2) by rw [feedback];ring,abs_div,abs_pow,
    abs_of_pos (by positivity : 0 < 1+((U (k j) z).1-ξ 0)^2),
    abs_mul,abs_of_pos rp] at e
  have u := xdist (K_sub (K_U (k j) hz)) 0
  have g := sq_le_sq.mpr (u.trans (le_abs_self _))
  have b := mul_le_of_le_one_right rp.le (xdist (K_sub hz) 0)
  have f : |T j z|^3/2 ≤ |T j z|^3/(1+((U (k j) z).1-ξ 0)^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith
end

end SparseMarkers
