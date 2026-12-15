import ExteriorEntropy.Gradient
import ExteriorEntropy.Capacity
import ExteriorEntropy.Raw

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {D i j : ℕ} {L : ℝ}

def keep (D : ℕ) : ℝ := ((D:ℝ)-1)/D
def density (r n : ℕ) : ℝ := (n:ℝ)/r^2
def score (k D r n : ℕ) (L : ℝ) : ℝ :=
  keep D^(k^2) * curve k r L (density r n)

lemma keep_range (hD : 2 ≤ D) : 0 ≤ keep D ∧ keep D ≤ 1 := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  unfold keep
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_one (by positivity : (0:ℝ) < D)).mpr (by linarith)⟩

lemma density_pos (r n : ℕ) : 0 ≤ density r n := by unfold density; positivity

lemma keep_pay (hD : 2 ≤ D) (hr : D ≤ r) :
    keep D * ((r:ℝ)+1) ≤ r := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hh : (D:ℝ) ≤ r := by exact_mod_cast hr
  unfold keep
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < D)]
  linarith

lemma budget_split (hD : 2 ≤ D) (n : ℕ) :
    keep D*n ≤ ((n-n/D:ℕ):ℝ) ∧ (n:ℝ) ≤ D*((n/D:ℕ)+1:ℝ) := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have h1 : ((n/D:ℕ):ℝ)*D ≤ n := by exact_mod_cast Nat.div_mul_le_self n D
  have h2 : (n:ℝ) < ((n/D:ℕ):ℝ)*D+D := by
    exact_mod_cast Nat.lt_div_mul_add (a := n) (by omega : 0 < D)
  rw [Nat.cast_sub (Nat.div_le_self n D),keep,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : (0:ℝ) < D)]
  constructor <;> linarith

lemma score_zero (k D r : ℕ) (L : ℝ) : score k D r 0 L = 0 := by
  simp [score,density,curve]

lemma score_mono (hk : L ≤ (k+1:ℝ)) (hD : 2 ≤ D) (hij : i ≤ j) :
    score (k+1) D r i L ≤ score (k+1) D r j L := by
  have hi : density r i ≤ density r j := div_le_div_of_nonneg_right
    (by exact_mod_cast hij : (i:ℝ) ≤ j) (by positivity)
  exact mul_le_mul_of_nonneg_left (curve_mono hk (by positivity) (density_pos ..) hi)
    (pow_nonneg (keep_range hD).1 _)

lemma score_cap (hD : 2 ≤ D) (hL : L ≤ 1) (k r n : ℕ) :
    r * score (k+1) D r n L ≤ ((k+1:ℝ)-L)*keep D*n := by
  by_cases hr : r = 0
  · subst r
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (keep_range hD).1) (by positivity)
  have h0 := keep_range hD
  have h1 : keep D^((k+1)^2) ≤ keep D := by
    simpa using pow_le_pow_of_le_one h0.1 h0.2
      (show 1 ≤ (k+1)^2 from one_le_pow₀ (by omega))
  have hk : L ≤ (↑(k+1:ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 := curve_pos hk (b := (r:ℝ)) (by positivity) (density_pos r n)
  unfold score
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h2)
    (Nat.cast_nonneg (α := ℝ) r)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show curve (k+1) r L (density r n) ≤ ((k+1:ℝ)-L)*r*density r n by
      simp [curve]) h0.1) (Nat.cast_nonneg (α := ℝ) r)).trans
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  unfold density
  apply le_of_eq
  field_simp

end ExteriorEntropy
end
