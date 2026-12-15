import ExactTuza.Tuza

/-! Picking a signed supporting price at any sufficiently large binomial row count, independently of the large-side cap. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

variable {n r a b j : ℕ}

def liftSize (n b : ℕ) := n+(n+b-1)/b

lemma lift_peak (n : ℕ) (hb : 2 ≤ b) : peak (liftSize n b) b = n := by
  have hu := Nat.mul_div_le (n+b-1) b
  have hl := Nat.lt_mul_div_succ (n+b-1) (by omega : 0 < b)
  have hcut : n+b-1+1 = n+b := by omega
  unfold peak liftSize
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega),mul_add]
    rw [Nat.succ_eq_add_one]
    nlinarith
  rw [Nat.le_div_iff_mul_le (by omega),mul_add b n]
  rw [mul_add b] at hl
  nlinarith

lemma binom_linear (hb : 2 ≤ b) (hn : 1 ≤ n) : n+b ≤ (n+b).choose b := by
  induction n, hn using Nat.le_induction with
  | base => rw [← Nat.choose_symm_add,Nat.choose_one_right]
  | succ n hn ih =>
    rw [show n+1+b = (n+b).succ by omega,show (n+b).succ.choose b =
      (n+b).choose (b-1)+(n+b).choose b by
        have h := Nat.choose_succ_succ (n+b) (b-1)
        rwa [show (b-1).succ=b by omega] at h]
    have := Nat.choose_pos (show b-1 ≤ n+b by omega)
    omega

lemma excess_zero (hb : 2 ≤ b) (hj : r < j) (a : ℕ) :
    price a b (↑r-a) j ≤ 0 := by
  have hh : (j:ℝ)+b ≤ (j+b).choose b := by exact_mod_cast binom_linear hb (by omega : 1 ≤ j)
  have hu : (r:ℝ)+1 ≤ j := by exact_mod_cast hj
  have hl : (a:ℝ)-j+(r-a) ≤ -1 := by linarith
  unfold price
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) ((j+b).choose b))]

lemma knot_value (hj : j ≤ r) (a b : ℕ) :
    price a b (↑r-a) j = total r b j := by
  rw [← price_zero hj]
  unfold price; ring

lemma knot_peak (h : Ready r b (r/(256*b)) (1024*b)) (hr : peak r b = n)
    (j a : ℕ) :
    price a b (↑r-a) j ≤ total r b n ∧
      (price a b (↑r-a) j = total r b n → j=n) := by
  by_cases he : j ≤ r
  · rw [knot_value he,Nat.cast_le,Nat.cast_inj,← hr]
    by_cases hx : j=peak r b
    · rw [hx]; simp
    have ht := total_lt h he hx
    exact ⟨ht.le,fun he => (ht.ne he).elim⟩
  have ht := excess_zero h.hb (not_le.mp he) a
  have hp : (0:ℝ)<total r b n := by
    have := h.hb
    exact_mod_cast (by unfold total; omega : 0<total r b n)
  exact ⟨ht.trans hp.le,fun he => ((ht.trans_lt hp).ne he).elim⟩

end ExactTuza
