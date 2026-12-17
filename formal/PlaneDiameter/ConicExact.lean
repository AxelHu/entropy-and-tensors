import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! Integer rational conic coordinates. Scaling the real part by √3 makes
both rotations by 120° and the squared metric rational. -/
namespace PlaneDiameter.Conic
structure Point where
  x : ℤ
  y : ℤ
  den : ℕ
deriving Repr

noncomputable def X (p : Point) : ℝ := (p.x : ℝ) / p.den
noncomputable def Y (p : Point) : ℝ := (p.y : ℝ) / p.den
noncomputable def toC (p : Point) : ℂ := ⟨X p / Real.sqrt 3, Y p⟩

def deltaX (p q : Point) : ℤ := p.x * q.den - q.x * p.den
def deltaY (p q : Point) : ℤ := p.y * q.den - q.y * p.den
def num (p q : Point) : ℕ := (deltaX p q).natAbs ^ 2 + 3 * (deltaY p q).natAbs ^ 2
def den2 (p q : Point) : ℕ := 3 * (p.den * q.den)^2
def lower (p q : Point) : ℕ := Nat.sqrt (10^28 * num p q / den2 p q)

theorem metric_sq (p q : Point) (hp : 0 < p.den) (hq : 0 < q.den) :
    dist (toC p) (toC q) ^ 2 * (den2 p q : ℝ) = (num p q : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  have hP : (p.den:ℝ) ≠ 0 := by positivity
  have hQ : (q.den:ℝ) ≠ 0 := by positivity
  have hAbs (z : ℤ) : ((z.natAbs : ℕ) : ℝ)^2 = (z:ℝ)^2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,toC,X,Y,den2,num,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow,hAbs,deltaX,deltaY,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [← sub_div,← sq,div_pow,h3]
  field_simp

theorem lower_spec (p q : Point) (hp : 0 < p.den) (hq : 0 < q.den) :
    (lower p q : ℝ) / 10^14 ≤ dist (toC p) (toC q) ∧
    dist (toC p) (toC q) < ((lower p q : ℝ)+1) / 10^14 := by
  let a := 10^28 * num p q
  let b := den2 p q
  have hb : 0 < b := by dsimp [b,den2]; positivity
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  have l : lower p q ^ 2 * b ≤ a :=
    (Nat.le_div_iff_mul_le hb).mp (Nat.sqrt_le' _)
  have u : a < (lower p q + 1)^2 * b :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_sqrt' _)
  have l' : (lower p q : ℝ) ^ 2 * b ≤ (10:ℝ)^28 * num p q := by exact_mod_cast l
  have u' : (10:ℝ)^28 * num p q < ((lower p q : ℝ) + 1)^2 * b := by exact_mod_cast u
  have he : dist (toC p) (toC q) ^ 2 * (b:ℝ) = (num p q : ℝ) := metric_sq _ _ hp hq
  rw [← he] at l' u'
  rw [show (10:ℝ)^28 * (dist (toC p) (toC q)^2 * b) =
      ((10:ℝ)^14 * dist (toC p) (toC q))^2 * b by ring] at l' u'
  have l₂ := (mul_le_mul_iff_left₀ hbr).mp l'
  have u₂ := (mul_lt_mul_iff_left₀ hbr).mp u'
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    rw [mul_comm]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp l₂
  · rw [lt_div_iff₀ (by norm_num)]
    rw [mul_comm]
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp u₂
end PlaneDiameter.Conic
