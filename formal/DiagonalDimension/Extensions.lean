import DiagonalDimension.Regroup
import DiagonalDimension.RateLimit

/-! Prefix and suffix extensions of a random perturbation at the observation scale. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

variable {Γ : Type*} [Fintype Γ] (S : Finset I) (ν : Law Γ) (Z : Γ → I → ℝ)

def N (n : ℕ) := shifted (D.law n) D.L (D.X S) ν Z

lemma N_floor (n : ℕ) : D.F S n ≤ D.N S ν Z n + fee I 2 :=
  shifted_ge _ _ _ _ _

theorem N_right (m n : ℕ) :
    D.N S ν Z m + D.F S n ≤ D.N S ν Z (m+n) + D.cost := by
  let s (x : W A m × Γ) := D.L x.1
  have hp := (maps_132 (D.law m) (D.law n) ν).action
    (maps_pair _ _ (maps_cat D.μ m n) (maps_id ν))
  have he : D.N S ν Z (m+n) = signal (indep (indep (D.law m) ν) (D.law n))
      (mulSc s D.L) (series s (join (D.X S) Z) (D.X S)) := by
    have hl : (fun p : (W A m × Γ) × W A n => D.L (cat (p.1.1,p.2))) = mulSc s D.L := by
      funext p
      exact D.L_cat (p.1.1,p.2)
    have hb : (fun p : (W A m × Γ) × W A n => D.X S (cat (p.1.1,p.2)) + Z p.1.2) =
        series s (join (D.X S) Z) (D.X S) := by
      funext p
      rw [X_cat]
      exact add_right_comm _ _ _
    have hh := (hp.signal_eq (fun p => D.L p.1) (fun p => D.X S p.1 + Z p.2)).symm
    exact hh.trans (congrArg₂ (signal (indep (indep (D.law m) ν) (D.law n))) hl hb)
  rw [he]
  exact series_bound (indep (D.law m) ν) s (join (D.X S) Z) (D.law n) D.L (D.X S)
     (fun p => D.Lne p.1) D.Lne D.Lone (D.X_cap S)

theorem N_left (m n : ℕ) :
    mean (D.law m) (fun x => D.N S ν (atScale (D.L x) Z) n) ≤
      D.N S ν Z (m+n) + fee I (2*1+1) := by
  let t (y : W A n × Γ) := D.L y.1
  let k (p : W A m × (W A n × Γ)) := D.L (cat (p.1,p.2.1))
  let f (p : W A m × (W A n × Γ)) :=
    grid (k p) (D.X S (cat (p.1,p.2.1)) + Z p.2.2)
  have hp := (maps_assoc (D.law m) (D.law n) ν).action
    (maps_pair _ _ (maps_cat D.μ m n) (maps_id ν))
  have he : D.N S ν Z (m+n) = CE (indep (D.law m) (indep (D.law n) ν)) k f :=
    (hp.ce (fun p => D.L p.1) (fun p => grid (D.L p.1) (D.X S p.1 + Z p.2))).symm
  rw [he]
  have hh := CE_coarse (indep (D.law m) (indep (D.law n) ν))
    (finer Prod.fst (fun p => t p.2)) k f (by
      intro p q e
      simp only [k,L_cat,(Prod.mk.inj e).1,show D.L p.2.1 = D.L q.2.1 from (Prod.mk.inj e).2])
  rw [CE_on_fst] at hh
  refine le_trans ?_ (add_le_add_left hh _)
  rw [←mean_const (D.law m) (fee I _),←mean_add]
  refine mean_mono _ fun x => ?_
  let Y := join (D.X S) (atScale (D.L x) Z) (Ω:=W A n)
  have hf : (fun y => f (x,y)) = fun y => tag (readout D.L (D.X S) t Y (x,y)) := by
    funext y
    unfold f k readout series mulSc grid
    rw [X_cat,L_cat]
    congr 2
    funext i
    simp only [Y,join,atScale,Pi.add_apply,Pi.mul_apply,Pi.div_apply]
    have := D.Lne x i
    field_simp
    ring
  rw [hf]
  exact recover_suffix _ _ _ _ _ D.Lne x

end DIFS

end DiagonalDimension
