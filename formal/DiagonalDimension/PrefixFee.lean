import DiagonalDimension.Wordsum
import DiagonalDimension.Extensions
import DiagonalDimension.Partitions

/-! Two partial scale labels and the prefix mesh: a fixed price against the fine output. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] (S : Finset I)

def tailKey (s p : I → ℝ) (y : W A n) := ((s,D.L y),tag p)

def fine (p : I → ℝ) (y : W A n) := grid (D.L y) (D.X S y + p)

def rest (m n : ℕ) := CE (indep (D.law m) (D.law n))
  (fun z => D.tailKey (D.L z.1) (D.P S z.1) z.2)
  (fun z => D.fine S (D.P S z.1) z.2)

omit [Fintype I] in
lemma fine_read (x : W A m) (y : W A n) :
    D.fine S (D.P S x) y = tag (readout D.L (D.X S) D.L (D.X S) (x,y)) := by
  unfold fine grid P readout series mulSc
  congr 1
  funext i
  simp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply]
  field_simp [D.Lne]
  ring

lemma pay_prefix (m n : ℕ) :
    D.F S m + D.rest S m n ≤ D.F S (m+n) + fee I (2*(1+2*D.radius)+1) := by
  let g := tags (readout D.L (D.X S) D.L (D.X S) (Ω:=W A m) (Γ:=W A n))
  let k (p : W A m × W A n) := (D.L p.1,D.L p.2)
  let q (p : W A m × W A n) := D.Q S p.1
  let μ := indep (D.law m) (D.law n)
  have hh : D.F S (m+n) = CE μ (mulSc D.L D.L) g := by
    unfold F signal
    rw [←(maps_cat D.μ m n).ce]
    simp only [L_cat,X_cat,g]
    rfl
  have he : D.rest S m n = CE μ (finer k q) g := by
    unfold rest
    simp_rw [D.fine_read S]
    rfl
  have h : D.F S m = CE μ k q := (CE_split (D.law m) (D.law n) D.L D.L (D.Q S)).symm
  rw [hh,he,h,CE_exchange]
  refine add_le_add (CE_coarse μ k _ g ?_) ?_
  · intro p r e
    simp only [k,Prod.mk.injEq] at e
    rw [mulSc,mulSc,e.1,e.2]
  · exact recover_prefix (D.law m) D.L (D.X S) (D.law n) D.L (D.X S)
      D.Lne D.Lne D.Lone (D.X_cap S)

end DIFS

end DiagonalDimension
