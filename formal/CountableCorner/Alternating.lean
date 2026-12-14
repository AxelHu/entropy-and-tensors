import CountableCorner.Label
import Mathlib.RingTheory.Localization.Away.Basic

/-! Two interlaced lists of relations. After a pairing, divisibility
extends forever; before pairing, either list has finite detectors. -/
namespace CountableCorner.Power
open LayerCriterion Submodule
noncomputable section
variable {R : Type*} [CommRing R] (p : R)

abbrev I := Bool × ℕ

def odd (n : ℕ) := decide (n % 2 = 1)

lemma large (b : Bool) (n : ℕ) : ∃ k ≥ n, odd k = b := by
  cases b
  · exact ⟨2*n,by omega,by simp [odd]⟩
  exact ⟨2*n+1,by omega,by simp [odd]⟩

abbrev e (R : Type*) [CommRing R] (b : Bool) (n : ℕ) := gen R (b,n)

def coeff (b : Bool) (n : ℕ) : R := if odd n = b then p^(n+1) else 1

def rows (i : I) :=
  coeff p i.1 i.2 • (e R i.1 i.2 - p • e R i.1 (i.2+1))

lemma step (b : Bool) (n : ℕ) :
    q (rows p) (coeff p b n • e R b n) =
    q (rows p) (coeff p b n • (p • e R b (n+1))) := by
  have h := q_rel (rows p) (b,n)
  rw [rows,smul_sub,map_sub,sub_eq_zero] at h
  exact h

abbrev Form := Bi R (I →₀ R) (Label (rows p))
variable {p} {U : Form p}

def z (U : Form p) (n : ℕ) := p^n • eval U (e R false n) (e R true n)

theorem divisibility (h : Both (q (rows p)) U) (n : ℕ) :
    z U n = p • z U (n+1) := by
  have a := fun y => horizontal h (step p false n) y
  have b := fun x => vertical h (step p true n) x
  simp only [coeff,scale_left,scale_right] at a b
  unfold z
  cases k : odd n
  · simp only [k,if_true,Bool.false_eq_true,if_false,one_smul] at a b
    rw [b,← mul_smul,← pow_succ,a,smul_comm p]
  · simp only [k,if_true,Bool.true_eq_false,if_false,one_smul] at a b
    rw [a,← mul_smul,← pow_succ,b,smul_comm p]

lemma multiple (h : Both (q (rows p)) U) (n k : ℕ) :
    z U n = p^k • z U (n+k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ih,divisibility h (n+k),← mul_smul,pow_succ, Nat.add_assoc]

variable (p)
abbrev S := Localization.Away p
abbrev unitInv : S p := IsLocalization.Away.invSelf p
abbrev aMap := algebraMap R (S p)

lemma pair (k : ℕ) : aMap p (p^k) * unitInv p ^ k = 1 := by
  rw [map_pow,← mul_pow,show aMap p p * unitInv p = 1 from
    IsLocalization.Away.mul_invSelf p,one_pow]

def score (b : Bool) (i : I) : S p :=
  if i.1 = b then unitInv p ^ i.2 else 0

def lin (b : Bool) : Label (rows p) →ₗ[R] S p :=
  fromLabels (rows p) (score p b) (by
    rintro ⟨d,n⟩
    simp only [rows,e,gen,map_smul,map_sub,Finsupp.linearCombination_single,one_smul]
    suffices score p b (d,n) = p • score p b (d,n+1) by rw [this,sub_self,smul_zero]
    by_cases h : d = b
    · simp only [score,h,if_true,Algebra.smul_def,pow_succ',← mul_assoc]
      rw [show algebraMap R (S p) p * unitInv p = 1 from
        IsLocalization.Away.mul_invSelf p,one_mul]
    simp [score,h])

@[simp] lemma lin_at (b : Bool) (i : I) :
    lin p b (v (rows p) i) = score p b i := fromLabels_val _ _ _ _

end
end CountableCorner.Power
