import SimilarityDimension.Radius
import SimilarityDimension.Grid
import DiagonalDimension.EntropyJoin
import Mathlib.Analysis.Subadditive

/-! Exact-map entropy and its elementary bound on the natural-scale reading. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

def exactH (n : ℕ) := (D.law n).H D.F
def h := D.μ.H id

lemma exact_sub : Subadditive D.exactH := by
  intro m n
  let u (z : W A m × W A n) := D.F z.1
  let v (z : W A m × W A n) := D.F z.2
  unfold exactH
  rw [←(maps_cat D.μ m n).entropy]
  refine ((indep (D.law m) (D.law n)).H_mono _ (finer u v) ?_).trans <|
    (H_pair_le _ u v).trans_eq (congrArg₂ (· + ·)
      ((maps_fst _ _).entropy D.F) ((maps_snd _ _).entropy D.F))
  intro w z he
  funext x
  have hp : D.F w.1 = D.F z.1 := (Prod.mk.inj he).1
  have hs : D.F w.2 = D.F z.2 := (Prod.mk.inj he).2
  rw [F_cat,F_cat,hp,hs]

lemma exact_bdd : BddBelow (Set.range fun n : ℕ => D.exactH n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (H_ge _ _) (Nat.cast_nonneg _)

def rate := D.exact_sub.lim

open Filter Topology

lemma exact_limit : Tendsto (fun n : ℕ => D.exactH n / n) atTop (𝓝 D.rate) :=
  D.exact_sub.tendsto_lim D.exact_bdd

lemma exact_cap (n : ℕ) : D.exactH n ≤ (n:ℝ) * D.h :=
  ((D.law n).H_mono _ id (fun _ _ h => congrArg _ h)).trans_eq (words_H D.μ D.pos n)

variable [FiniteDimensional ℝ E]

def Q (w : W A n) := bucket (D.P w)
def reading (n : ℕ) := CE (D.law n) D.L D.Q

lemma reading_nn (n : ℕ) : 0 ≤ D.reading n := CE_nn _ _ _

lemma reading_exact (n : ℕ) : D.reading n ≤ D.exactH n := by
  refine le_trans (CE_mono (D.law n) D.L D.Q D.F ?_) (CE_le _ _ _)
  intro x y h e
  have hb : D.B x = D.B y := by rw [←F_zero,←F_zero,e]
  rw [Q,Q,P,P,h,hb]

lemma reading_cap (n : ℕ) : D.reading n ≤ (n:ℝ)*D.h :=
  (D.reading_exact n).trans (D.exact_cap n)


end SIFS

end SimilarityDimension
