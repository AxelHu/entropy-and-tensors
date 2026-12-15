import ExteriorEntropy.Log
import ExteriorEntropy.Complement

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}
variable [FiniteDimensional K V] [Finite K] {L : ℝ}

def surcharge (s : Finset (Submodule K V)) (r : ℕ) :=
  lg (Nat.card K) (width s) - lg (Nat.card K) r

/-- Log-cardinality corrected by lambda times the ordinary-width charge. -/
def amount (s : Finset (Submodule K V)) (r : ℕ) (L : ℝ) :=
  lg (Nat.card K) s.card - L*surcharge s r

lemma surcharge_pos (hs : uniform s r) (hne : s.Nonempty) (hr : 0 < r) :
    0 ≤ surcharge s r := sub_nonneg.mpr
  (lg_mono (two_field K) hr (width_at_least hs hne))

lemma surcharge_cost (hs : uniform s r) (hne : s.Nonempty) (hr : 0 < r) :
    surcharge s r*r ≤ 2*((width s:ℝ)-r) :=
  lg_step (two_field K) hr (width_at_least hs hne)

lemma amount_pos (hs : uniform s r) (hne : s.Nonempty) (hr : 0 < r) (hL : L ≤ 1) :
    0 ≤ amount s r L := by
  have h1 := lg_mono (two_field K) (hr.trans_le (width_at_least hs hne)) (width_limit hs)
  rw [lg_mul _ (card_pos.mpr hne) hr] at h1
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (surcharge_pos hs hne hr) hL).trans
    (by unfold surcharge;linarith))

lemma amount_upper (hs : uniform s r) (hne : s.Nonempty) (hr : 0 < r) (hL : 0 ≤ L) :
    amount s r L ≤ ((width s:ℝ)-r)*(r+1:ℝ) := by
  have h1 := lg_mono (two_field K) (card_pos.mpr hne) (count_complement hs hne)
  rw [lg_base (two_field K),Nat.cast_mul,Nat.cast_sub (width_at_least hs hne),
    Nat.cast_succ] at h1
  exact (sub_le_self _ (mul_nonneg hL (surcharge_pos hs hne hr))).trans h1

lemma amount_floor (hs : uniform s r) (hne : s.Nonempty) (hr : 0 < r) (L : ℝ) :
    amount s r L ≤ lg (Nat.card K) (r*s.card) - lg (Nat.card K) (width s+r) +
       1 + (1-L)*surcharge s r := by
  have hw := width_at_least hs hne
  have hw' := hr.trans_le hw
  have hh : width s + r ≤ width s * Nat.card K := by
    have h2 := Nat.mul_le_mul_left (width s) (two_field K)
    omega
  have h1 := lg_mono (two_field K) (by omega) hh
  rw [lg_mul _ hw' Nat.card_pos,lg_self (two_field K)] at h1
  rw [lg_mul _ hr (card_pos.mpr hne)]
  unfold amount surcharge
  linarith only [h1]

end ExteriorEntropy
end
