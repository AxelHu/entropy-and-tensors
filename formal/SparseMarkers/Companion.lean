import SparseMarkers.Offsets

/-! The companion digit cannot create an arbitrarily small positive observation. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

def Ledger (j : ℕ) : Prop :=
  ∀ l, Mark l → l ≤ h j → ∀ z ∈ K, Reserve l (U l z)

lemma donor_split {j : ℕ} (his : Ledger j) {z : E} (hz : z ∈ K) :
    Q z ≤ 2*r^(3*k (j+1)) ∨ r^(6*h j+2) ≤ Q z := by
  rcases classify hz with e|e
  · left; linarith [pw (3*k (j+1))]
  cases e with
  | neg l _ he => left;linarith [pw (3*l),pw (3*k (j+1))]
  | pos l m small he =>
    rcases mark_zones m j with h|h
    · right
      have hg := ordinary_reserve he
      rw [abs_of_nonneg (by linarith [pw (3*l)] : 0 ≤ Q z)] at hg
      exact (pm (by omega)).trans hg
    · left;linarith [pm (show 3*k (j+1) ≤ 3*l by omega),le_abs_self (Q z)]
  | special l m u hu e =>
    subst z
    rcases mark_zones m j with h|h
    · have hr := his l m h u hu
      unfold Reserve at hr
      by_cases hn : Q (U l u) ≤ 0
      · left;linarith [pw (3*k (j+1))]
      · right
        rw [abs_of_nonneg (not_le.mp hn).le] at hr
        exact (pm (by omega)).trans hr
    · left
      have g : |Q (U l u)| ≤ 2*r^(3*l) := PQ l (K_apply mG hu)
      linarith [pm (show 3*k (j+1) ≤ 3*l by omega),le_abs_self (Q (U l u))]

lemma φ_floor {x b : ℝ} (hb : 0 ≤ b) (hx : -b ≤ x) : -(b^3) ≤ φ x := by
  by_cases h : 0 ≤ x
  · exact le_trans (neg_nonpos.mpr (by positivity)) (φ_nonneg h)
  · have g := (not_le.mp h).le
    have hh := pow_le_pow_left₀ (neg_nonneg.mpr g) (neg_le.mp hx) 3
    have e : φ (-x) ≤ (-x)^3 := div_le_self (by exact pow_nonneg (neg_nonneg.mpr g) _)
      (by linarith [sq_nonneg (-x)])
    rw [φ_odd] at e
    linarith

lemma reserve_right (l : ℕ) {z : E} (hz : z ∈ K)
    (he : -(r^(2*l+1)) ≤ (U l z).1-ξ 0) : Reserve l (U l z) := by
  have g := φ_floor (pw _).le he
  rw [cube_power,show 3*(2*l+1) = 6*l+3 by omega] at g
  have ht : r^(6*l+2) ≤ Q (U l z) := by
    unfold Q
    linarith [(Uy_bound l hz).1,pdrop (show 6*l+1 < 6*l+2 by omega),
      pdrop (show 6*l+2 < 6*l+3 by omega),pw (6*l+3)]
  exact ht.trans (le_abs_self _)

lemma reserve_left (l : ℕ) {z : E} (hz : z ∈ K)
    (he : (U l z).1-ξ 0 ≤ -(r^(2*l))) : Reserve l (U l z) := by
  have g := φ_neg (pw _).le (abs_le.mp (xdist (K_sub (K_U l hz)) 0)).1 he
  rw [cube_power,show 3*(2*l) = 6*l by omega] at g
  have ht : r^(6*l+2) ≤ -Q (U l z) := by
    unfold Q
    linarith [(Uy_bound l hz).2,pdrop (show 6*l < 6*l+1 by omega),
      pdrop (show 6*l+1 < 6*l+2 by omega),pw (6*l+2)]
  exact ht.trans (neg_le_abs _)

lemma helper_res {i : ℕ} (his : Ledger i) {z : E} (hz : z ∈ K) :
    Reserve (h (i+1)) (U (h (i+1)) z) := by
  let l := h (i+1)
  have ht := kmin i
  rcases donor_split his hz with small|big
  · have he := mul_le_mul_of_nonneg_left small γp.le
    have e : γ*(2*r^(3*k (i+1))) ≤ r^(l+1) := by
      have eq : γ*(2*r^(3*k (i+1))) = 2*r^(4+3*k (i+1)) := by
        rw [pow_add];unfold γ;ring
      rw [eq]
      have hlt : l+1 < 4+3*k (i+1) := by dsimp [l,h];omega
      linarith [pdrop hlt,pw (4+3*k (i+1))]
    apply reserve_right l hz
    rw [Ux,show 2*l+1=l+(l+1) by omega,pow_add,←mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ Δ l from del_nonneg (mh i)])
      (pw _).le
  · have he := mul_le_mul_of_nonneg_left big γp.le
    have hlt : 4+(6*h i+2) < l := by dsimp [l,h];rw [ks];omega
    have e : 1024*r^l ≤ γ*r^(6*h i+2) := by
      unfold γ;rw [←pow_add];exact pdrop hlt
    have hd : Δ l ≤ r^l := (del_helper i).trans (pm (by dsimp [l,h];omega))
    apply reserve_left l hz
    rw [Ux,show 2*l=l+l by omega,pow_add,←mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [pw l]) (pw _).le
end

end SparseMarkers
