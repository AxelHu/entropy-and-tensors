import ExteriorSieve.Large

noncomputable section
namespace ExteriorSieve

variable {n r m h c g q T u L k : ℕ}


lemma factorial (a : ℕ) (h : 2*a^2 ≤ T) : a^T ≤ T.factorial := by
  let b := T/2
  let d := T-b
  have y : a^2 ≤ b + 1 := by unfold b; omega
  have z := Nat.factorial_mul_pow_le_factorial (m := b) (n := d)
  rw [show b+d=T by unfold d b;omega] at z
  rcases a with _|a
  · rcases T with _|T
    · simp
    · simp
  calc
    _ ≤ (a+1)^(2*d) := Nat.pow_le_pow_right (by omega) (by unfold d b;omega)
    _ ≤ (b+1)^d := by rw [pow_mul];exact Nat.pow_le_pow_left y d
    _ ≤ _ := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)).trans z

def scale (h q : ℕ) := 12*q*q^(8192*(h+2))

lemma tail_budget (hq : 2 ≤ q) (hn : 4096 ≤ n) (hg : g ≤ (h+2)*n)
    (ht : 2*(scale h q)^2 ≤ n/4096) :
    ((12*q:ℝ)^(n/4096)/(Nat.factorial (n/4096) : ℝ)) * (q:ℝ)^g ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  have v := Nat.mul_le_mul_left (h+2) (show n ≤ 8192*(n/4096) by omega)
  have w : g ≤ 8192*(h+2)*(n/4096) := by linarith only [hg,v]
  have z := factorial _ ht
  unfold scale at z
  rw [mul_pow,←pow_mul] at z
  exact_mod_cast (Nat.mul_le_mul_left ((12*q)^(n/4096))
    (Nat.pow_le_pow_right (by omega : 0 < q) w)).trans z

def front (h q : ℕ) : ℝ :=
  4 * ((2^h*((h:ℝ)+2)+2)*2) * Real.exp (12*q) + 12*q*Real.exp (6*q)*Real.exp 3 + 4

lemma majorant_budget (s : Regime q n r m h c)
    (ht : 2*(scale h q)^2 ≤ n/4096) :
    majorant q r h (n/4096) (n/4) (target h n r m) * (q:ℝ)^(target h n r m)
      ≤ front h q * (q:ℝ)^r := by
  have e := s.exp
  have p : (0:ℝ) < q := by exact_mod_cast (show 0 < q by have := s.prime; omega)
  have l := tail_budget s.prime s.size (Nat.sub_le ((h+2)*n) (debit h m*r)) ht
  have u : (1:ℝ) ≤ (q:ℝ)^r := by exact_mod_cast (show 1 ≤ q^r by omega)
  have v : (r:ℝ) ≤ (q:ℝ)^r := by
    have := s.ambient
    exact_mod_cast (show r ≤ q^r by omega)
  have w : (2*(n/4 : ℕ):ℝ)+1 ≤ (q:ℝ)^r := by
    exact_mod_cast (show 2*(n/4)+1 ≤ q^r by omega)
  unfold majorant front census
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  push_cast
  unfold target
  linarith only [l,u,
    mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 12*q*Real.exp (6*q)*Real.exp 3 by positivity),
    mul_le_mul_of_nonneg_left w
      (show (0:ℝ) ≤ 4*((2^h*((h:ℝ)+2)+2)*2)*Real.exp (12*q) by positivity)]

end ExteriorSieve
end
