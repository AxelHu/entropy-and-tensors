import SimilarityDimension.Gain
import SimilarityOverlap.Candidates

/-! Separation tests for a finite list of representatives, uniformly throughout their small cells. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real

open SimilarityOverlap
variable (V : Submodule ℝ E) {g j l : ℕ} {t τ : ℝ}

def NextTo (j : ℕ) (x y : W A n) :=
  D.L x = D.L y ∧ 4^j * D.Gap x y ≤ factor E

def Apart (j l : ℕ) (τ : ℝ) (x y : W A n) :=
  ∃ u v : W A n, D.NextTo (j+l/2) x u ∧ D.NextTo (j+l/2) y v ∧
    ∃ i, exp (-(128*τ*l)) < |amp (D.moving V) j u i - amp (D.moving V) j v i|

abbrev Window (A E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : ℕ) :=
  Label E × W A g

def response (m : ℕ) (t : ℝ) (e : Window A E g → Prop) (x : W A n) :=
  mean (D.source g m) (fun a => bit (e (D.lens t (x,a))))

def Detects (g m n j l : ℕ) (t τ : ℝ) : Prop :=
  ∀ (x : W A n) (C : Finset (W A n)), (C.card:ℝ) ≤ exp (16*τ*l) →
    (∀ y ∈ C, D.NextTo j x y) →
    ∃ e : Window A E g → Prop,
      (∀ u, D.NextTo (j+l/2) x u → 1/2 ≤ D.response m t e u) ∧
      (∀ y ∈ C, D.Apart V j l τ x y →
        ∀ v, D.NextTo (j+l/2) y v → D.response m t e v ≤ exp (-(32*τ*l)))

end SIFS


open Real AffineOverlap
variable {Ω R I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

namespace Atlas
variable {D : Atlas Ω R I J} {s m : ℕ}

namespace Route
variable (P : D.Route s m)

open SimilarityOverlap
variable {Γ : Type*} [Fintype Γ] (ν : Law Γ) (hν : ∀ z, 0 < ν.p z)

variable {Z : Type*} (O : Ω × Γ → Z)

lemma fresh_chance (i : ℕ) (x : Ω × Γ) (e : Z → Prop) :
    (P.tree ν hν).chance i x (fun w => e (O w)) =
      mean (post D.μ (P.key i) x.1) (fun u => mean ν fun a => bit (e (O (u,a)))) := by
  rw [Tree.chance,Tree.avg,P.tree_cond]
  exact mean_indep _ _ (fun u a => bit (e (O (u,a))))


end Route
end Atlas

end SimilarityDimension
