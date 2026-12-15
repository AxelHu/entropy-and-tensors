import SimilarityDimension.Imitation

/-! One bad-list bound for each fixed displacement. The same arc is used at all contraction labels. -/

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

def confusion (D : SIFS A E) (δ C h : ℝ) (r : ℝ → ℝ) (z : E) (w : W A k × W A m) :=
  D.imitates (r (D.L w.1)) h (D.extended δ h) C ((D.O w.1)⁻¹ z) w.2

lemma orbit_risk (hc : D.Compares H k L η) (hL : 0 < L)
    (hz : ‖z‖ ≤ R) (hr : R ≤ L*exp (-h)^2)
    [Nonempty (Fin n)] (hn : exp ((1-2*δ)*h) ≤ n)
    (arc : ShortArc H z R (2*(C+1+finrank ℝ E+R)) (exp (-h)) n)
    {r : ℝ → ℝ} {G : ℝ → W A m → Prop}
    (hg : ∀ x : W A k, D.Safe H δ c R (C+1) h (r (D.L x)) (G (D.L x))) :
    pct (indep (D.law k) (D.law m)) (D.confusion δ C h r z) ≤ 2*exp (-(c*h))+η := by
  let P (y : W A m) (a : ℝ) (u : Spin E) := G a y ∧
    D.imitates (r a) h (D.extended δ h) C (u z) y
  let Q (i : Fin n) (w : W A k × W A m) := G (D.L w.1) w.2 ∧
    D.imitates (r (D.L w.1)) h (D.extended δ h) (C+1) ((D.O w.1)⁻¹ (arc.g i z)) w.2
  let μ := indep (D.law k) (D.law m)
  have h₁ (i : Fin n) : pct μ (fun w => P w.2 (D.L w.1) (D.O w.1)⁻¹) ≤ pct μ (Q i)+η :=
    hc.fresh hL P (Q i) (arc.mem i)
      (fun _ _ _ he hu => ⟨he.1,imitates.enlarge (z:=z) hz hr hu he.2⟩)
  have h₂ := mean_mono (uniform (Fin n)) h₁
  rw [mean_const,mean_add,mean_const] at h₂
  have h₃ : (mean (uniform (Fin n)) fun i => pct μ (Q i)) ≤ exp (-(c*h)) := by
    unfold μ
    simp_rw [pct_prod (D.law k)]
    rw [mean_mul (uniform (Fin n)) (D.law k) (fun i x => pct (D.law m) (fun y => Q i (x,y)))]
    refine le_trans (mean_mono _ fun x => ?_) (mean_const _ _).le
    exact (hg x).2 (z:=z) (n:=n) hz hn arc (D.O x)⁻¹
  have h₄ : pct μ (fun w => ¬G (D.L w.1) w.2) ≤ exp (-(c*h)) := by
    unfold μ; rw [pct_prod]
    exact (mean_mono _ fun x => (hg x).1).trans (mean_const _ _).le
  refine (pct_split μ _ (fun w => G (D.L w.1) w.2)).trans
    ((add_le_add h₄ h₂).trans ?_)
  linarith only [h₃]

end SIFS

end SimilarityDimension
