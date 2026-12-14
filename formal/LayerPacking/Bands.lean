import LayerPacking.Band

/-! Summing a geometric sequence of windows. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


lemma dyadic (d : ℕ) : (d:ℝ) + 1 ≤ 2^d ∧ (d:ℝ)^2 ≤ 2*2^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ (2:ℝ) d]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) d]

lemma sum_cost (d : ℕ) :
    (((4*2^d:ℕ):ℝ) * (4*(2^(2*d):ℕ)) +
    ((d:ℝ) * ((8*((4*d+2:ℕ):ℝ)+5)*(2^(2*d):ℕ)) +
    32*((2^(2*d):ℕ):ℝ)^2/(2:ℝ)^d - 32*((2^(2*d):ℕ):ℝ)^2/(2:ℝ)^(d+d))) ≤
    192 * ((2^(2*d):ℕ):ℝ) * (2:ℝ)^d := by
  push_cast
  have h := dyadic d
  have h₀ : (0:ℝ) < 2^d := by positivity
  have h₁ : ((2:ℝ)^(2*d)) = (2^d)^2 := by rw [mul_comm,pow_mul]
  rw [h₁]
  have e : 32*((2^d:ℝ)^2)^2/2^d = 32*(2^d)^2*2^d := by field_simp
  rw [e]
  linarith [mul_le_mul_of_nonneg_right h.2 (sq_nonneg ((2:ℝ)^d)),
    mul_le_mul_of_nonneg_right h.1 (sq_nonneg ((2:ℝ)^d)),
    show (0:ℝ) ≤ 32*((2^d:ℝ)^2)^2/2^(d+d) by positivity,
    pow_pos h₀ 3,sq_nonneg ((2:ℝ)^d)]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

lemma high_cover (hp : p.Prime) (hX : Primary p X) (hz : BoxZero T U V L)
    {B : ℕ} (c : cod p U + cod p V + cod p L ≤ B)
    {h : ℕ} (hh : (B:ℝ)^2 < (2:ℝ)^h) (d n : ℕ) :
    Cover p T (fun t => 4 * 2^d ≤ t ∧ t < 4 * 2^(d+n) ∧ t < B)
      (n*((8*(h:ℝ)+5)*B) + 32*(B:ℝ)^2/2^d - 32*(B:ℝ)^2/2^(d+n)) := by
  induction n with
  | zero => exact empty_cover (by simp;omega) (by simp)
  | succ n ih =>
    have h' := band hp hX hz c (show 0 < 2^(d+n) by positivity) hh
    apply ih.join h'
    · intro t ht
      rw [show d+n.succ = d+n+1 by omega,pow_succ] at ht
      omega
    · push_cast
      rw [show d+n.succ = d+n+1 by omega,pow_succ (2:ℝ) (d+n)]
      rw [div_mul_eq_div_div]
      linarith [show 32*(B:ℝ)^2/2^(d+n) = 2 * (16*(B:ℝ)^2/2^(d+n)) by ring]

lemma finite_cover (hp : p.Prime) (hX : Primary p X) (hz : BoxZero T U V L) {d : ℕ}
    (c : cod p U + cod p V + cod p L ≤ ((2^(2*d):ℕ):ℝ)) :
    Cover p T (fun t => t < 2^(2*d))
      (192 * ((2^(2*d):ℕ):ℝ) * (2:ℝ)^d) := by
  have hh : ((2^(2*d):ℕ):ℝ)^2 < (2:ℝ)^(4*d+2) := by
    push_cast
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega)
  apply (low_cover hp hz c (4*2^d)).join (high_cover hp hX hz c hh d d) _ (sum_cost d)
  intro t ht
  rw [show d+d=2*d by omega]
  omega

end
end LayerPacking
