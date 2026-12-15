import SimilarityDimension.OrbitRisk

/-! Uniform ambiguity bound under a short, rapidly mixing intervening word. -/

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

def Resists (D : SIFS A E) (H : Subgroup (Spin E)) (δ c R C h : ℝ) :=
  ∀ (k m : ℕ) (r : ℝ → ℝ),
    D.Compares H k (exp (3*h)) (exp (-h)) →
    (∀ x : W A k, D.Ready m (r (D.L x)) h) →
    ∀ z : E, ‖z‖ ≤ R → exp (-(δ*h)) ≤ ‖(active H).starProjection z‖ →
      pct (indep (D.law k) (D.law m)) (D.confusion δ C h r z) ≤ exp (-(c*h))

theorem resists (D : SIFS A E) (hs : D.Strict)
    (hc : IsClosed (H : Set (Spin E))) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧
      ∀ᶠ h : ℝ in atTop, D.Resists H δ c R C h := by
  obtain ⟨δ,p,hd,hd',hp,ht⟩ := D.focus (H:=H) hs hR (by linarith : 0 ≤ C+1)
  obtain ⟨c,hc',hb⟩ := exists_between (lt_min hp zero_lt_one)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hb
  refine ⟨δ,c,hd,hd',hc',?_⟩
  filter_upwards [ht,active_arc hc hd R (2*(C+1+finrank ℝ E+R)),late_exp zero_lt_one R,
    late_decay h1 4,late_decay h2 2] with h ht' ha hR' h3 h4
  intro k m r hh hr z hz hz'
  obtain ⟨n,hn,⟨arc⟩⟩ := ha z hz hz'
  letI := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp ((exp_pos _).trans_le hn))
  have hr' : R ≤ exp (3*h)*exp (-h)^2 := by
    rw [sq,←exp_add,←exp_add,show 3*h+(-h+ -h)=1*h by ring]
    exact hR'.le
  choose! G hg using fun y (hy : D.Ready m (r y) h) => ht' m (r y) hy
  refine (orbit_risk (G:=G) (r:=r) hh (exp_pos _) hz hr' hn arc
    (fun x => hg _ (hr x))).trans ?_
  rw [one_mul] at h4
  linarith

end SIFS

end SimilarityDimension
