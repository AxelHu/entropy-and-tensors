import DiagonalDimension.Past
import DiagonalDimension.Potential

/-! The random signed scale path is entirely fixed by the word of linear parts. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A : Type*} {l t n a : ℕ} (d : A)

lemma readBlock_congr {x y : W A t}
    (h : ∀ i ∈ sites t a n, x i = y i) :
    readBlock d a n x = readBlock d a n y := by
  funext j
  unfold readBlock atAge
  split
  · exact h _ (by simp [sites,clock];omega)
  · rfl

lemma refresh_away (x z : W A t) {s : Finset (Fin t)} (hs : Disjoint (sites t a n) s) :
    readBlock d a n (refresh s x z) = readBlock d a n x := by
  apply readBlock_congr
  exact fun i hi => if_neg (disjoint_left.mp hs hi)

lemma refresh_read (x z : W A t) (a n : ℕ) :
    readBlock d a n (refresh (sites t a n) x z) = readBlock d a n z :=
  readBlock_congr d fun _ h => if_pos h

variable {A I : Type*} [Fintype A] {M : ℕ}

namespace DIFS
variable (D : DIFS A I)

def fallback := Classical.choice D.nonempty

def block (a n : ℕ) (x : W A t) := readBlock D.fallback a n x
def past (x : W A t) (a : ℕ) := D.L (D.block 0 a x)

lemma block_colors (a n : ℕ) {x y : W A t} (h : D.colors x = D.colors y) :
    D.colors (D.block a n x) = D.colors (D.block a n y) := by
  funext i
  change D.r (atAge D.fallback x _) = D.r (atAge D.fallback y _)
  unfold atAge
  split
  · exact congrFun h _
  · rfl

lemma past_colors {x y : W A t} (h : D.colors x = D.colors y) : D.past x = D.past y :=
  funext fun j => D.L_colors (D.block_colors 0 j h)

lemma past_succ (x : W A t) (a : ℕ) :
    D.past x (a+1) = D.r (atAge D.fallback x a) * D.past x a := by
  have h : (fun j : Fin a => D.block 0 (a+1) x j.succ) = D.block 0 a x := by
    funext j
    apply congrArg (atAge D.fallback x)
    dsimp
    omega
  simp only [past,L,List.ofFn_succ,h,rat]
  simp [block,readBlock]

structure Regime (M : ℕ) : Prop where
  fast : ∀ x i, 2 * |D.r x i| ≤ 1
  slow : ∀ x i, 1 ≤ (M:ℝ) * |D.r x i|

def path (hr : D.Regime M) (x : W A t) : ScalePath I M where
  r := D.past x
  start i := by simp [past,L,rat]
  nz j i := D.Lne _ _
  fast j i := by
    rw [past_succ,Pi.mul_apply,abs_mul,←mul_assoc]
    exact mul_le_of_le_one_left (abs_nonneg _) (hr.fast _ _)
  slow j i := by
    rw [past_succ,Pi.mul_apply,abs_mul,←mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _) (hr.slow _ _)

end DIFS

end DiagonalDimension
