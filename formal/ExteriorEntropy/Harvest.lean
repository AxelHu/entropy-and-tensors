import ExteriorEntropy.Shallow

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable {D Q : ℕ} {L : ℝ}

lemma deep_single (hD : 2 ≤ D) (hL' : L ≤ 1) (r k n : ℕ) :
    r * score (k+2) D r n L ≤ ((k+2:ℝ)*1-L)*((n-n/D:ℕ):ℝ) := by
  have h1 := score_cap hD hL' (k+1) r n
  rw [Nat.cast_succ] at h1
  have h2 : 0 ≤ (k+2:ℝ)-L := by linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith only [h1,mul_le_mul_of_nonneg_left (budget_split hD n).1 h2]

lemma deep_rich (hD : 2 ≤ D) (hL : 0 ≤ L) (hL' : L ≤ 1) (r k n : ℕ) :
    r * score (k+2) D r n L ≤ ((k+2:ℝ)*(2*D)-L)*((n/D:ℕ)+1:ℝ) := by
  have h1 := score_cap hD hL' (k+1) r n
  rw [Nat.cast_succ] at h1
  have h2 : 0 ≤ (k+2:ℝ)-L := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h3 := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) (keep_range hD).2
  have h4 := mul_le_mul_of_nonneg_left (h3.trans (budget_split hD n).2) h2
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have h5 : (k+2-L)*D ≤ (k+2:ℝ)*(2*D)-L := by
    nlinarith only [hd,hL',mul_nonneg hL (Nat.cast_nonneg (α := ℝ) D),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) D)]
  linarith only [h1,h4,mul_le_mul_of_nonneg_right h5
    (by positivity : 0 ≤ ((n/D:ℕ)+1:ℝ))]

theorem harvest [FiniteDimensional K V] [Finite K] (hs : uniform s r)
    (hD : 2 ≤ D) (hr : start (k+2) D ≤ r) (hL : 0 ≤ L) (hL' : L ≤ 1)
    (hw : width s+n+2 ≤ Nat.card K^Q) (hn : Nat.card K^(pad (k+2) r D Q+n) ≤ s.card) :
    hasPivot s r k (Nat.card K^(pad (k+1) (r-1) D Q+(n-n/D))) ∨
    r*score (k+2) D r n L ≤ raw s r (k+2) L := by
  have h0 := (start_degree _ _).trans hr
  have hp : k+2 ≤ r := by omega
  have h1 : n/D + (n-n/D) = n := Nat.add_sub_of_le (Nat.div_le_self ..)
  rcases lt_or_ge (n/D) (2*D*r^2) with h|h
  · rcases short_or_pivot hs (k := k) (by omega) hw hn
      (show n/D + 1 + (n-n/D) ≤ n+1 by omega) with ht|ht
    · exact Or.inl ht
    right
    exact (shallow hD hr hL hL' h).trans (by simpa using batch_raw hp hL' ht)
  rcases split_or_pivot hs (k := k) (by omega) hw hn h1 h with ht|ht|ht
  · exact Or.inl ht
  · right
    exact (deep_single hD hL' r k n).trans (by simpa using batch_raw hp hL' ht)
  right
  refine (deep_rich hD hL hL' r k n).trans ?_
  simpa using batch_raw hp hL' ht

end ExteriorEntropy
end
