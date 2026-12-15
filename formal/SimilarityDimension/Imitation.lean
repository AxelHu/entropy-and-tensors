import SimilarityDimension.Focus
import SimilarityDimension.SoftEvent

/-! Comparing nonlinear detection events via conditional mixing, with an independent fresh tail. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

def imitates (D : SIFS A E) (a h M C : ℝ) (z : E) (y : W A m) :=
  reaches (D.law m) (D.closeUp a) (exp (-h)) M C (D.closeUp a y+z)

lemma imitates.enlarge (hz : ‖z‖ ≤ R) (hr : R ≤ L*exp (-h)^2)
    {y : W A m} {u v : Spin E} (he : L * dist u v < 1)
    (hx : D.imitates a h M C (v z) y) :
    D.imitates a h M (C+1) (u z) y := by
  obtain ⟨w,hw,hh⟩ := hx
  refine ⟨w,hw,(norm_sub_le_norm_sub_add_norm_sub _ (D.closeUp a y+v z) _).trans ?_⟩
  rw [add_sub_add_left_eq_sub,norm_sub_rev (v z)]
  have hle : ‖u z-v z‖ ≤ exp (-h)^2 := by
    have h0 := (mat u - mat v).le_opNorm z
    rw [spin_dist] at he
    refine h0.trans ((mul_le_mul_of_nonneg_left (hz.trans hr) (norm_nonneg _)).trans ?_)
    rw [←mul_assoc,mul_comm _ L]
    exact mul_le_of_le_one_left (sq_nonneg _) he.le
  linarith only [hle,hh]

omit [FiniteDimensional ℝ E] in
lemma Compares.fresh (hc : D.Compares H k L η) (hL : 0 < L)
    (P : W A m → ℝ → Spin E → Prop) (Q : W A k × W A m → Prop)
    {u : Spin E} (hu : u ∈ H)
    (ha : ∀ x : W A k, ∀ y : W A m, ∀ v, P y (D.L x) v →
      L * dist ((D.O x)⁻¹*u) v < 1 → Q (x,y)) :
    pct (indep (D.law k) (D.law m)) (fun w => P w.2 (D.L w.1) (D.O w.1)⁻¹) ≤
      pct (indep (D.law k) (D.law m)) Q+η := by
  rw [pct_prod_avg,pct_prod_avg,←mean_const (D.law m) η,←mean_add]
  exact mean_mono _ fun y => Compares.event D hc hL (P y) (fun x => Q (x,y)) hu (fun x => ha x y)

end SIFS

end SimilarityDimension
