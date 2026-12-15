import DiagonalDimension.Mask
import DiagonalDimension.Surprise
import DiagonalDimension.Fluctuation
import DiagonalDimension.RegroupWords

/-! Information and contraction histories measured on a deterministic coordinate schedule. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable (S T : Mask I n)

def atom (U : Finset I) (a : A) := (D.r a,keep U (D.b a))
def nearCell (U : Finset I) (a : A) := grid (D.r a) (keep U (D.b a))

def fineInfo (U : Finset I) := surprise D.μ D.r (D.nearCell U)
def fullInfo (U : Finset I) := info D.μ (D.atom U)

def finePrice (U : Finset I) := mean D.μ (D.fineInfo U)
def fullPrice (U : Finset I) := mean D.μ (D.fullInfo U)

def lowSum (x : W A n) := ∑ j, D.fineInfo (S j) (x j)
def highSum (x : W A n) := ∑ j, D.fullInfo (S j) (x j)
def lowPrice := ∑ j, D.finePrice (S j)
def highPrice := ∑ j, D.fullPrice (S j)

def travel (i : I) (U : Finset I) (a : A) :=
  if i ∈ U then -Real.log |D.r a i| else 0

def lengthAt (x : W A n) (i : I) := ∑ j, D.travel i (S j) (x j)

lemma travel_nn (i : I) (U : Finset I) (a : A) : 0 ≤ D.travel i U a := by
  unfold travel
  split
  · exact neg_nonneg.mpr (Real.log_nonpos (D.rpos _ _).le (D.rlt _ _).le)
  · rfl

lemma length_mean (i : I) :
    (∑ j, mean D.μ (D.travel i (S j))) = duration S i * D.chi i := by
  have he (j : Fin n) : mean D.μ (D.travel i (S j)) = if i ∈ S j then D.chi i else 0 := by
    by_cases h : i ∈ S j
    · rw [if_pos h]
      exact mean_eq _ fun _ _ => if_pos h
    · unfold travel
      simp [h]
  simp_rw [he]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

variable [Fintype I]

lemma length_all (x : W A n) (i : I) :
    D.lengthAt (fun _ => univ) x i = -Real.log |D.L x i| := by
  rw [D.L_log]
  simp [lengthAt,travel]

lemma length_center (i : I) : duration (n:=n) (fun _ : Fin n => (univ : Finset I)) i = n := by
  simp [duration,onTime]

lemma fine_group (hm : 0 < m) (U : Finset I) :
    (D.group hm).finePrice U = D.F U m := surprise_mean _ _ _
lemma full_group (hm : 0 < m) (U : Finset I) :
    (D.group hm).fullPrice U = D.E U m := info_mean _ _

end DIFS

end DiagonalDimension
