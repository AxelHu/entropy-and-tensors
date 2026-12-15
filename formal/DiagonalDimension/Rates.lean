import DiagonalDimension.Capacity
import DiagonalDimension.Exponent
import DiagonalDimension.Radius
import DiagonalDimension.Types
import Mathlib.Analysis.Subadditive

/-! Block entropies at exact and natural scales. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

def X (S : Finset I) (x : W A n) := keep S (D.B x)

def label (S : Finset I) (x : W A n) := (D.L x,D.X S x)
def Q (S : Finset I) (x : W A n) := grid (D.L x) (D.X S x)
def E (S : Finset I) (n : ℕ) := (D.law n).H (D.label S)
def F (S : Finset I) (n : ℕ) := signal (D.law n) D.L (D.X S)
def h := D.μ.H id

variable (S : Finset I)

lemma X_cat (w : W A m × W A n) :
    D.X S (cat w) = D.X S w.1 + D.L w.1 * D.X S w.2 := by
  simp only [X,B_cat,map_add,keep_mul]

lemma label_cat (w v : W A m × W A n)
    (hp : D.label S w.1 = D.label S v.1) (hs : D.label S w.2 = D.label S v.2) :
    D.label S (cat w) = D.label S (cat v) := by
  have hp' := Prod.mk.inj hp
  have hs' := Prod.mk.inj hs
  simp only [label,L_cat,X_cat,hp'.1,hp'.2,hs'.1,hs'.2]

lemma E_sub : Subadditive (D.E S) := by
  intro m n
  let u (z : W A m × W A n) := D.label S z.1
  let v (z : W A m × W A n) := D.label S z.2
  unfold E
  rw [←(maps_cat D.μ m n).entropy]
  exact ((indep (D.law m) (D.law n)).H_mono _ (finer u v) fun w z h =>
      D.label_cat S w z (Prod.mk.inj h).1 (Prod.mk.inj h).2).trans <|
    (H_pair_le _ u v).trans_eq (congrArg₂ (· + ·)
      ((maps_fst _ _).entropy (D.label S)) ((maps_snd _ _).entropy (D.label S)))

lemma E_bdd : BddBelow (Set.range fun n : ℕ => D.E S n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (H_ge _ _) (Nat.cast_nonneg _)

def R := (D.E_sub S).lim

open Filter Topology

lemma E_limit : Tendsto (fun n : ℕ => D.E S n / n) atTop (𝓝 (D.R S)) :=
  (D.E_sub S).tendsto_lim (D.E_bdd S)

lemma E_cap (n : ℕ) : D.E S n ≤ (n:ℝ) * D.h :=
  ((D.law n).H_mono _ id (fun _ _ h => congrArg _ h)).trans_eq (words_H D.μ D.pos n)

lemma F_nn (n : ℕ) : 0 ≤ D.F S n := CE_nn _ _ _

lemma F_exact (n : ℕ) : D.F S n ≤ D.E S n :=
  (CE_le _ _ _).trans ((D.law n).H_mono _ (D.label S) fun _ _ e => by
    simp only [(Prod.mk.inj e).1,(Prod.mk.inj e).2])

lemma F_cap (n : ℕ) : D.F S n ≤ (n:ℝ) * D.h :=
  (D.F_exact S n).trans (D.E_cap S n)

variable [Fintype I]

lemma X_cap (x : W A n) (i : I) : |D.X S x i| ≤ (D.radius:ℝ) := by
  by_cases hi : i ∈ S
  · simpa [X,hi] using D.Bcap x i
  · simp [X,hi]

lemma F_deletion (T : Finset I) (n : ℕ) :
    D.F S n ≤ D.F T n + (((S \ T).card:ℝ)*Real.log (2*D.radius + 3)
         + (n:ℝ)*∑ i ∈ S \ T, D.chi i) := by
  rw [←D.mean_log]
  exact coordinate_cap (D.law n) T D.L D.B D.Lpos D.Lone (Nat.cast_nonneg D.radius) D.Bcap

end DIFS

end DiagonalDimension
