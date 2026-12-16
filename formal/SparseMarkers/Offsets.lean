import SparseMarkers.Loop

/-! The scale separation needed to exclude other exits. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

lemma pnext (l : ℕ) : r^(l+1) = r^l/1024 := by rw [pow_succ];dsimp [r];ring
lemma pdrop {m n : ℕ} (he : m < n) : 1024*r^n ≤ r^m := by
  have g := pm (m:=m+1) (n:=n) he
  rw [pnext] at g
  linarith

lemma q_dist (j : ℕ) (z : E) : |q j z| * w j = |Q z - v j| := by
  rw [←qeq,abs_mul,abs_of_pos (wp _)]

lemma isolate (j : ℕ) (z : E) (he : Q z ≤ v j/2 ∨ 2*v j ≤ |Q z|) : Far j z := by
  unfold Far
  apply le_of_mul_le_mul_right _ (wp j)
  rw [q_dist]
  rcases he with h|h
  · linarith [neg_le_abs (Q z-v j),wv j,wp j]
  · have hh := abs_sub (Q z-v j) (-v j)
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_of_pos (vp _)] at hh
    linarith [wv j,wp j]

lemma zero_far {j : ℕ} {z : E} (he : Q z ≤ 0) : Far j z :=
  isolate j z (.inl (by linarith [vp j]))

lemma ordinary_far {j l : ℕ} {z : E} (hl : l ≤ h j) (he : r^(3*l)/40 ≤ Q z) :
    Far j z := by
  apply isolate;right
  have ht := kmin j
  unfold h at hl
  have e := pdrop (show 3*l < 6*k j+1 by omega)
  linarith [(v_bound j).2,pw (6*k j+1),le_abs_self (Q z)]

lemma prior_far {j l : ℕ} {z : E} (hl : l < k j) (hr : Reserve l z) : Far j z := by
  unfold Reserve at hr
  exact isolate j z (.inr (by linarith [pdrop (show 6*l+2 < 6*k j+1 by omega), (v_bound j).2,pw (6*k j+1)]))

lemma later_far {j l : ℕ} {z : E} (hl : k (j+1) ≤ l) (he : |Q z| ≤ 2*r^(3*l)) :
    Far j z := by
  apply isolate;left
  have e := pdrop (show 6*k j+1 < 3*l by rw [ks] at hl;omega)
  linarith [(v_bound j).1,pw (3*l),le_abs_self (Q z)]

lemma helper_far (i : ℕ) {z : E} (hz : z ∈ K) :
    Far (i+1) (U (h (i+1)) z) := by
  let l := h (i+1)
  have ht := kmin (i+1)
  have h1 : |(U l z).1-ξ 0| ≤ 3*r^(l+4) := by
    rw [Ux,abs_mul,abs_of_pos (pw _),pow_add,show 3*(r^l*r^4) = r^l*(3*r^4) by ring]
    apply mul_le_mul_of_nonneg_left _ (pw _).le
    have hq := abs_le.mp (Qbound (K_sub hz))
    have hd : Δ l ≤ γ := (del_helper i).trans (pm (by omega))
    have hn : 0 ≤ Δ l := del_nonneg (mh i)
    change |Δ l-γ*Q z| ≤ 3*γ
    rw [abs_le];constructor <;> nlinarith [γp]
  have hh := pow_le_pow_left₀ (abs_nonneg _) h1 3
  rw [mul_pow,cube_power] at hh
  have g := (φ_bounds _ (xdist (K_sub (K_U l hz)) 0)).2
  have b := Uy_bound l hz
  have h2 : Q (U l z) ≤ 29*w (i+1) := by
    have hx : r^(3*(l+4)) ≤ w (i+1) := pm (by dsimp [l,h];omega)
    have hs : r^(6*l+1) ≤ w (i+1) := pm (by dsimp [l,h];omega)
    unfold Q
    linarith [le_abs_self (φ ((U l z).1-ξ 0))]
  exact isolate (i+1) (U l z) (.inl (by linarith [wv (i+1),wp (i+1)]))
end

end SparseMarkers
