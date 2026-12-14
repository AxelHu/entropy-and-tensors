import LayerPacking.Band
import LayerPacking.Interpolation

/-! Summing a geometric sequence of windows. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


lemma quadratic (d : ℕ) : 160 * (d:ℝ)^2 + 42*d ≤ 74 * 4^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    cases d with
    | zero => norm_num
    | succ d =>
      rw [pow_succ (4:ℝ) (d+1)];push_cast at *
      linarith [sq_nonneg (d:ℝ),Nat.cast_nonneg (α:=ℝ) d]

lemma sum_cost {B d : ℕ} (c : B ≤ 2^(5*d)) :
    (278*(B:ℝ)*4^d + (((2*d:ℕ):ℝ) * ((8*((10*d+2:ℕ):ℝ)+5)*(B:ℝ)) +
    32*(B:ℝ)^2/2^(3*d) - 32*(B:ℝ)^2/2^(3*d+2*d))) ≤
    384 * (B:ℝ) * 4^d := by
  push_cast
  have h : (B:ℝ) ≤ 4^d * 2^(3*d) := by
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,←pow_add,show 2*d+3*d=5*d by omega]
    exact_mod_cast c
  have e : 32*(B:ℝ)^2/2^(3*d) ≤ 32*B*4^d := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(3*d))]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) B)]
  linarith [mul_le_mul_of_nonneg_right (quadratic d) (Nat.cast_nonneg (α:=ℝ) B),
    show (0:ℝ) ≤ 32*(B:ℝ)^2/2^(3*d+2*d) by positivity]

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

omit [Finite W] [IsAddCyclic W] in
lemma low_windows (hp : p.Prime) (hz : BoxZero T U V L) {B : ℝ}
    (c : cod p U + cod p V + cod p L ≤ B) (d : ℕ) :
    Cover p T (fun t => t < 4*2^(3*d)) (278 * B * 4^d) := by
  rw [pow_mul,show (2:ℕ)^3=8 by norm_num]
  have h : 0 < (8:ℕ)^d := by positivity
  have aux (i : ℕ) (hi : 0 < i) :
      Cover p T (fun t => i*8^d ≤ t ∧ t ≤ i*8^d + 8^d) (64 * B * 4^d) := by
    have h₁ := Nat.le_mul_of_pos_left (8^d) hi
    exact window hp hz c (by omega) (by omega) (by omega)
  have h₁ := (initial hp hz c d).join (aux 1 (by decide))
    (R:=fun t => t < 2*8^d) (by intros;omega) le_rfl
  have h₂ := h₁.join (aux 2 (by decide)) (R:=fun t => t < 3*8^d) (by intros;omega) le_rfl
  exact h₂.join (aux 3 (by decide)) (by intros;omega) (by linarith)

lemma finite_cover (hp : p.Prime) (hX : Primary p X) (hz : BoxZero T U V L) {d B : ℕ}
    (c : cod p U + cod p V + cod p L ≤ B) (hc : B ≤ 2^(5*d)) :
    Cover p T (fun t => t < B) (384 * B * (4:ℝ)^d) := by
  have hh : (B:ℝ)^2 < (2:ℝ)^(10*d+2) := by
    have h : (B:ℝ) ≤ 2^(5*d) := by exact_mod_cast hc
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) h 2)
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (by omega)
  apply (low_windows hp hz c d).join (high_cover hp hX hz c hh (3*d) (2*d)) _ (sum_cost hc)
  intro t ht
  rw [show 3*d+2*d=5*d by omega]
  omega

end
end LayerPacking
