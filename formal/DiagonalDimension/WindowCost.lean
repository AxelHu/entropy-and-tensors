import DiagonalDimension.Backward
import DiagonalDimension.Credit
import DiagonalOverlap.Slots

/-! Window responses in an actual finite history equal the potential along its product path. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

lemma sum_age (m n : ℕ) (f : ℕ → ℝ) :
    ∑ j : Candidate m n, f (age j) = ∑ j ∈ range (n*m), f j := by
  simp only [Candidate,Fintype.sum_prod_type,age]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,Nat.mul_succ,sum_range_add]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    exact congrArg (_ + ·) (Fin.sum_univ_eq_sum_range (fun j => f (n*m+j)) n)

variable {A I : Type*} [Fintype A] {t m n a M : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I) (ε : ℝ)

def charge (a n : ℕ) (x : W A t) := D.score S ε (D.past x a) (D.block a n x)

def billAt (a : ℕ) (j : Candidate m n) (x : W A t) := D.charge S ε (a+age j) n x

lemma charge_past (x y : W A t) (h : ∀ i, clock i < a+n → x i = y i) :
    D.charge S ε a n x = D.charge S ε a n y := by
  have h1 : D.block 0 a x = D.block 0 a y :=
    readBlock_congr _ fun i hi => h i (by have := (mem_filter.mp hi).2.2; omega)
  have h2 : D.block a n x = D.block a n y :=
    readBlock_congr _ fun i hi => h i (mem_filter.mp hi).2.2
  rw [charge,charge,past,past,h1,h2]

lemma charge_response (x : W A t) (h : n+a ≤ t) :
    response (fun _ => D.μ) (sites t a n) (D.charge S ε a n) x =
      D.potential S ε (D.past x a) n := by
  have hd : Disjoint (sites t 0 a) (sites t a n) :=
    disjoint_left.mpr fun i hi hi' => by
      have := (mem_filter.mp hi).2.2
      have := (mem_filter.mp hi').2.1
      omega
  unfold response
  simp only [charge,past,block,refresh_away _ _ _ hd,refresh_read]
  exact maps_readBlock D.fallback D.μ h (D.score S ε (D.past x a))

lemma total_cost (hr : D.Regime M) (x : W A t) (ht : ends a m n ≤ t) :
    pathTotal (fun _ => D.μ) (slot clock a) (D.billAt S ε (m:=m) (n:=n) a) x +
      D.stake S ε (D.path hr x) n a =
      D.stake S ε (D.path hr x) n (a+n*m) := by
  rw [stake,stake,sum_range_add,add_comm,add_right_inj,←sum_age]
  refine sum_congr rfl fun j _ => D.charge_response S ε x ?_
  have := age_lt j
  unfold ends at ht
  omega

end DIFS

end DiagonalDimension
