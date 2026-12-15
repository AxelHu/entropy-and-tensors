import ExteriorEntropy.Polynomial

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {Q A B D T₀ : ℕ} {y L z : ℝ}

lemma allocate (ha : 1 ≤ A) (hb : 1 ≤ B) (ht : 1 ≤ T₀)
    (hr : A*B*T₀ ≤ r) (hy : 1 < B*(y/r^2)) :
    ∃ Q : ℕ, T₀ ≤ Q ∧ A*(r:ℝ)*Q ≤ y ∧ r ≤ (2*A*B)*Q ∧
      y ≤ (((2*A*B)*Q:ℕ):ℝ)^2 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr' : (0:ℝ) < r := by positivity
  rw [←mul_div_assoc,one_lt_div (by positivity : (0:ℝ)<r^2)] at hy
  have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hy.le)
    (by positivity : (0:ℝ)<B)
  let Q := ⌊y/(A*r:ℝ)⌋₊
  have hl : (Q:ℝ) ≤ y/(A*r:ℝ) := Nat.floor_le (by positivity)
  have hu : y/(A*r:ℝ) < (Q:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<A*r)] at hu
  rw [le_div_iff₀ (by positivity : (0:ℝ)<A*r)] at hl
  have h1 : r < A*B*(Q+1) := by
    have h : (r:ℝ) < (A:ℝ)*B*(Q+1) := by
      apply lt_of_mul_lt_mul_right _ hr'.le
      linarith only [hy,mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ)<B)]
    exact_mod_cast h
  have hQ : T₀ ≤ Q := by
    by_contra! h
    exact h1.not_ge ((Nat.mul_le_mul_left (A*B) h).trans hr)
  have h2 : r ≤ (2*A*B)*Q := by
    have h3 := Nat.mul_le_mul_left (A*B) (show Q+1 ≤ 2*Q by omega)
    linarith only [h1,h3]
  have h3 : (Q+1:ℝ)*A ≤ ((2*A*B*Q:ℕ):ℝ) := by
    have h4 := Nat.mul_le_mul_right A (show Q+1 ≤ 2*Q by omega)
    have h5 := Nat.le_mul_of_pos_right (2*Q*A) hb
    exact_mod_cast (by linarith only [h4,h5] : (Q+1)*A ≤ 2*A*B*Q)
  refine ⟨Q,hQ,by linarith only [hl],h2,?_⟩
  have h4 : (r:ℝ) ≤ ((2*A*B*Q:ℕ):ℝ) := by exact_mod_cast h2
  linarith only [hu,mul_le_mul h3 h4 hr'.le (by positivity)]

lemma rounded (hD : 2 ≤ D) (hy : 0 ≤ y) {A : ℕ} (ha : y ≤ (A:ℝ)^2) :
    ∃ n : ℕ, keep D*y ≤ n ∧ (n:ℝ) ≤ keep D*y+1 ∧ n ≤ A^2 := by
  have hk := keep_range hD
  let n := ⌈keep D*y⌉₊
  refine ⟨n,Nat.le_ceil _,(Nat.ceil_lt_add_one (mul_nonneg hk.1 hy)).le,?_⟩
  exact Nat.ceil_le.mpr (by rw [Nat.cast_pow];exact (mul_le_of_le_one_left hy hk.2).trans ha)

end ExteriorEntropy
end
