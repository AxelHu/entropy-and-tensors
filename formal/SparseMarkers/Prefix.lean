import SparseMarkers.Dust

/-! The branch following the distinguished sequence and its alternatives. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

def P (l : ℕ) (z : E) : E := (ξ 0+r^l*(z.1-ξ l),r^(6*l)*z.2)
def U (l : ℕ) (z : E) : E := P l (G z)

lemma P0 (z : E) : P 0 z = z := by
  apply Prod.ext <;> dsimp [P] <;> ring

lemma Ps (l : ℕ) (z : E) : P (l+1) z = P l (A (1-bit l) z) := by
  apply Prod.ext
  · dsimp [P,A]
    rw [xi_rec l,pow_succ];ring
  · dsimp [P,A]
    rw [show 6*(l+1) = 6*l+6 by omega,pow_add];ring

lemma K_P (l : ℕ) : Set.MapsTo (P l) K K := by
  induction l with
  | zero => intro z hz; rwa [P0]
  | succ l ih =>
    intro z hz
    rw [Ps]
    apply ih
    rcases binary l with h|h
    · rw [h,sub_zero]; exact K_apply mA1 hz
    · rw [h,sub_self]; exact K_apply mA0 hz

lemma K_U (l : ℕ) : Set.MapsTo (U l) K K := fun _ hz => K_P l (K_apply mG hz)

lemma Px (l : ℕ) {z : E} (hz : z ∈ K) : |(P l z).1-ξ 0| ≤ r^l := by
  dsimp [P];rw [add_sub_cancel_left,abs_mul,abs_of_pos (pw _)]
  exact mul_le_of_le_one_right (pw _).le (xdist (K_sub hz) _)

lemma Py (l : ℕ) {z : E} (hz : z ∈ K) :
    0 ≤ (P l z).2 ∧ (P l z).2 ≤ 2*r^(6*l+1) := by
  have h := (K_sub hz).2
  dsimp [P]
  rw [pow_succ]
  exact ⟨mul_nonneg (pw _).le h.1,by nlinarith [pw (6*l)]⟩

lemma Ux (l : ℕ) (z : E) :
    (U l z).1-ξ 0 = r^l*(Δ l-γ*Q z) := by
  dsimp [U,P,G,B,Δ];ring

lemma Uy (l : ℕ) (z : E) :
    (U l z).2 = r^(6*l)*(d+γ*(z.1-ξ 0)) := rfl

lemma Uy_bound (l : ℕ) {z : E} (hz : z ∈ K) :
    r^(6*l+1)/2 ≤ (U l z).2 ∧ (U l z).2 ≤ 2*r^(6*l+1) := by
  have hb := By r (K_sub hz)
  change r^(6*l+1)/2 ≤ r^(6*l)*(B r z).2 ∧ r^(6*l)*(B r z).2 ≤ _
  exact ⟨by rw [pow_succ]; nlinarith [pw (6*l)],(Py l (K_apply mG hz)).2⟩

lemma cube_power (l : ℕ) : (r^l)^3 = r^(3*l) := by rw [←pow_mul,Nat.mul_comm]
lemma yfine (l : ℕ) : 2*r^(6*l+1) ≤ r^(3*l)/512 := by
  have h := pm (m:=3*l+1) (n:=6*l+1) (by omega)
  rw [pow_succ r (3*l)] at h
  dsimp [r] at *
  linarith

lemma PQ (l : ℕ) {z : E} (hz : z ∈ K) : |Q (P l z)| ≤ 2*r^(3*l) := by
  have e := (φ_bounds _ (xdist (K_sub (K_P l hz)) 0)).2
  have g := pow_le_pow_left₀ (abs_nonneg _) (Px l hz) 3
  rw [cube_power] at g
  have b := Py l hz
  unfold Q
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg b.1]
  linarith [yfine l,pw (3*l)]

lemma pos_exit {z : E} (hz : z ∈ K) (l : ℕ) (he : 2/5 ≤ z.1-ξ l) :
    r^(3*l)/40 ≤ Q (P l z) := by
  have hh : r^l*(2/5) ≤ (P l z).1-ξ 0 := by
    dsimp [P]; rw [add_sub_cancel_left]; exact mul_le_mul_of_nonneg_left he (pw _).le
  have c := φ_low (mul_nonneg (pw _).le (by norm_num)) (abs_le.mp
    (xdist (K_sub (K_P l hz)) 0)).2 hh
  rw [mul_pow,cube_power] at c
  unfold Q
  linarith [(Py l hz).1,pw (3*l)]

lemma neg_exit {z : E} (hz : z ∈ K) (l : ℕ) (he : z.1-ξ l ≤ -(2/5)) :
    Q (P l z) ≤ -(r^(3*l)/40) := by
  have hh : (P l z).1-ξ 0 ≤ -(r^l*(2/5)) := by
    dsimp [P]; rw [add_sub_cancel_left,← mul_neg];exact mul_le_mul_of_nonneg_left he (pw _).le
  have c := φ_neg (mul_nonneg (pw _).le (by norm_num)) (abs_le.mp
    (xdist (K_sub (K_P l hz)) 0)).1 hh
  rw [mul_pow,cube_power] at c
  unfold Q
  linarith [(Py l hz).2,yfine l,pw (3*l)]
end

end SparseMarkers
