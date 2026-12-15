import ExteriorEntropy.Allocation

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {D Q : ℕ} {x y L : ℝ}

def scale (k D : ℕ) := 8*D*(k+2)

lemma scale_pos (k : ℕ) (hD : 2 ≤ D) : 1 ≤ scale k D := by
  unfold scale
  exact Nat.succ_le_of_lt (by positivity)

lemma priced (hD : 2 ≤ D) (hQ : 2*D+16 ≤ Q) (hr : scale k D ≤ r)
    (hy : scale k D*(r:ℝ)*Q ≤ y) (hx : 0 ≤ x) (hx' : x*r ≤ 2*(k+2:ℝ)*y)
    (hn : (n:ℝ) ≤ keep D*y+1) :
    (pad (k+2) r D Q:ℝ) + n + 1 + x ≤ y := by
  have h1 : 4*D*pad (k+2) r D Q ≤ scale k D*r*Q := by
    unfold pad scale
    linarith only [Nat.mul_le_mul_left (4*D*(k+2)*r) hQ]
  have hp : 0 < r := lt_of_lt_of_le (scale_pos _ hD) hr
  have hq : 0 < Q := by omega
  have h2 : 8*D ≤ scale k D*r*Q :=
    ((Nat.le_mul_of_pos_right _ (show 0 < k+2 by omega)).trans
      (Nat.le_mul_of_pos_right _ hp)).trans (Nat.le_mul_of_pos_right _ hq)
  have h3 : 4*(D:ℝ)*pad (k+2) r D Q ≤ scale k D*(r:ℝ)*Q := by exact_mod_cast h1
  have h4 : 8*(D:ℝ) ≤ scale k D*(r:ℝ)*Q := by exact_mod_cast h2
  have h5 : 8*(D:ℝ)*(k+2:ℝ) ≤ r := by exact_mod_cast hr
  have h6 : 4*(D:ℝ)*x ≤ y := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(k+2:ℝ) by positivity)
    linarith only [hx',mul_le_mul_of_nonneg_right h5 hx]
  have hd : (0:ℝ) < D := by positivity
  have he : keep D*D = (D:ℝ)-1 := div_mul_cancel₀ _ hd.ne'
  apply le_of_mul_le_mul_left _ hd
  linarith only [h3,h4,h6,hy,mul_le_mul_of_nonneg_left hn hd.le,
    congrArg (fun z => z*y) he, (by positivity : (0:ℝ) ≤ D)]

lemma size_with_pad [FiniteDimensional K V] [Finite K] (hs : uniform s r)
    (hne : s.Nonempty) (hD : 2 ≤ D) (hQ : 2*D+16 ≤ Q) (hr : scale k D ≤ r)
    (hk : k+2 ≤ r) (hL : L ≤ 1)
    (hy : scale k D*(r:ℝ)*Q ≤ amount s r L)
    (hx : raw s r (k+2) L ≤ (k+2:ℝ)*amount s r L)
    (hn : (n:ℝ) ≤ keep D*amount s r L+1) :
    (width s+r)*Nat.card K^(pad (k+2) r D Q+n) ≤ r*s.card := by
  have hp : 0 < r := by omega
  have hq := two_field K
  have hN := card_pos.mpr hne
  have hW := hp.trans_le (width_at_least hs hne)
  have h1 := (surcharge_paid hs hne hk hL).trans (mul_le_mul_of_nonneg_left hx
    (by norm_num : 0 ≤ (2:ℝ)))
  rw [←mul_assoc 2] at h1
  have h2 := priced hD hQ hr hy
    (mul_nonneg (sub_nonneg.mpr hL) (surcharge_pos hs hne hp)) h1 hn
  rw [←lg_iff hq (by positivity) (by positivity),lg_mul _ (by omega) (by positivity),
    lg_base hq,Nat.cast_add]
  linarith only [amount_floor hs hne hp L,h2]

end ExteriorEntropy
end
