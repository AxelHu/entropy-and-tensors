import SparseMarkers.Residual

/-! Separating the primary clusters in the horizontal coordinate. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

def strip (n : ℕ) (z : E) : E := (r^n*(H z).1,r^(6*n)*(H z).2)
def R (n j : ℕ) : ℝ := r^n*(γ*w j)

lemma strip0 (z : E) : strip 0 z = H z := by simp [strip]

lemma stripS (n : ℕ) (z : E) : strip (n+1) z = A 0 (strip n z) := by
  apply Prod.ext <;> dsimp [strip,A]
  · rw [pow_succ];ring
  · rw [show 6*(n+1)=6*n+6 by omega,pow_add];ring

lemma K_strip (n : ℕ) : Set.MapsTo (strip n) K K := by
  induction n with
  | zero => intro z hz;rw [strip0];exact K_apply mH hz
  | succ n ih => intro z hz;rw [stripS];exact K_apply mA0 (ih hz)

lemma strip_x (n : ℕ) {z : E} (hz : z ∈ K) :
    3/8*r^n ≤ (strip n z).1 ∧ (strip n z).1 ≤ 5/8*r^n := by
  have hb := Bx (1/2) (K_sub hz)
  have he : 3/8 ≤ (H z).1 ∧ (H z).1 ≤ 5/8 := by
    dsimp [H,B,γ,r] at hb ⊢
    constructor <;> linarith
  dsimp [strip]; constructor <;> nlinarith [pw n]

lemma strip_y (n : ℕ) {z : E} (hz : z ∈ K) :
    0 ≤ (strip n z).2 ∧ (strip n z).2 ≤ 2*r^(6*n+1) := by
  have h := (K_sub (K_apply mH hz)).2
  dsimp [strip]
  rw [pow_succ]
  exact ⟨mul_nonneg (pw _).le h.1,by nlinarith [pw (6*n)]⟩

lemma read_H {z : E} (hz : z ∈ K) (h1 : 1/4 ≤ z.1) (h2 : z.1 ≤ 3/4) :
    ∃ u ∈ K, z=H u := by
  rcases K_cases hz with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · dsimp [A,r] at h1;linarith [(K_sub hu).1]
  · dsimp [A,r] at h2;linarith [(K_sub hu).1]
  · have g := Bx r (K_sub hu)
    dsimp [G,B,γ,r] at h1 g;linarith
  · exact ⟨u,hu,rfl⟩

lemma read_zero {z : E} (hz : z ∈ K) (h2 : z.1 ≤ 3/4*r) :
    ∃ u ∈ K, z=A 0 u := by
  rcases K_cases hz with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · exact ⟨u,hu,rfl⟩
  · dsimp [A,r] at h2;linarith [(K_sub hu).1]
  · have g := Bx r (K_sub hu)
    dsimp [G,B,γ,r] at h2 g;linarith
  · have g := Bx (1/2) (K_sub hu)
    dsimp [H,B,γ,r] at h2 g;linarith

lemma read_strip (n : ℕ) {z : E} (hz : z ∈ K)
    (h1 : 1/4*r^n ≤ z.1) (h2 : z.1 ≤ 3/4*r^n) :
    ∃ u ∈ K, z=strip n u := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero,mul_one] at h1 h2
    simpa only [strip0] using read_H hz h1 h2
  | succ n ih =>
    obtain ⟨t,ht,rfl⟩ := read_zero hz (h2.trans
      (mul_le_mul_of_nonneg_left ((pm (show 1 ≤ n+1 by omega)).trans (le_of_eq (pow_one _)))
        (by norm_num)))
    rw [pow_succ] at h1 h2
    dsimp [A] at h1 h2
    have b : 1/4*r^n ≤ t.1 := le_of_mul_le_mul_left (by linarith) rp
    have c : t.1 ≤ 3/4*r^n := le_of_mul_le_mul_left (by linarith) rp
    obtain ⟨u,hu,rfl⟩ := ih ht b c
    exact ⟨u,hu,(stripS _ _).symm⟩

lemma Rp (n j : ℕ) : 0 < R n j := mul_pos (pw _) (mul_pos γp (wp _))

lemma Ru (n j : ℕ) : R n j ≤ r^n/8 := by
  have hh : γ*w j ≤ 1/8 :=
    (mul_le_of_le_one_right γp.le (pu _)).trans (by norm_num [γ,r])
  unfold R
  linarith [mul_le_mul_of_nonneg_left hh (pw n).le]

lemma horizontal (n j : ℕ) (x y : E) :
    |(strip n x).1-(strip n y).1| = R n j*|q j x - q j y| := by
  rw [←abs_of_pos (Rp n j),← abs_mul]
  have g : (strip n x).1-(strip n y).1 = -(R n j*(q j x-q j y)) := by
    dsimp [strip,H,B,R]
    rw [show r^n * (γ*w j)*(q j x-q j y) =
      r^n*γ*(q j x*w j - q j y*w j) by ring,qeq,qeq]
    ring
  rw [g,abs_neg]

lemma report (n j : ℕ) {x z : E} (hx : x ∈ K) (hz : z ∈ K)
    (he : eu (strip n x) z ≤ R n j) :
    ∃ y ∈ K, z=strip n y ∧ |q j x - q j y| ≤ 1 := by
  have g := (components (strip n x) z).1.trans ((eu_compare _ _).1.trans he)
  have e := abs_le.mp g
  obtain ⟨y,hy,rfl⟩ := read_strip n hz
    (by linarith [Ru n j,strip_x n hx]) (by linarith [Ru n j,strip_x n hx])
  refine ⟨y,hy,rfl,?_⟩
  rw [horizontal n j] at g
  exact le_of_mul_le_mul_left (by simpa using g) (Rp n j)
end

end SparseMarkers
