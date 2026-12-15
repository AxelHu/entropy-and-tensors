import SimilarityDimension.JointRisk
import SimilarityDimension.LookAhead

/-! An actual one-cell decision rule from the two guard segments, uniformly for every finite list. -/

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

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

variable {d K : ℝ}

def Scans (D : SIFS A E) (H : Subgroup (Spin E)) (K τ : ℝ) (l : ℕ) : Prop :=
  ∀ f k n j m : ℕ, ∀ t : ℝ, Even l →
    K*grain l ≤ f → D.Compares H k (exp (3*grain l)) (exp (-grain l)) →
    n*D.high+octave j+2*grain l ≤ t →
    (∀ G : W A (f+k), D.Ready m (offset j (D.L G)) (grain l)) →
      D.Detects (active H) (f+k) m n j l t τ

theorem scan_eventually (D : SIFS A E) (hs : D.Strict) (hf : D.Full)
    (hc : IsClosed (H : Set (Spin E))) (hv : D.Stable (active H)) :
    ∃ K τ : ℝ, 0 < K ∧ 0 < τ ∧ ∀ᶠ l : ℕ in atTop, D.Scans H K τ l := by
  obtain ⟨δ,c,hδ,hδ',hc',hr⟩ := D.resists hs hc D.halo_nn D.blur_nn
  obtain ⟨d,J,hd,hJ,hw⟩ := D.avoids hf (half_pos hδ)
  obtain ⟨τ,hτ,hu,hp⟩ := pricing hd hc' hδ D
  refine ⟨max J (2/D.low),τ,lt_max_of_lt_left hJ,hτ,?_⟩
  filter_upwards [hp,grain_grows.eventually (D.typical hδ),
    grain_grows.eventually (resolves (E:=E) hδ hδ'),grain_grows.eventually hr,
    grain_grows.eventually hw] with l hp' hty hres hrt hh
  intro f k n j m t he h₀ hmix ht ha x S hS hn
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left _ _) (grain_nn l)).trans h₀
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (grain_nn l)).trans h₀
  have hz : 2*grain l ≤ f*D.low := by
    rw [div_mul_eq_mul_div] at h₂
    exact (div_le_iff₀ D.low_pos).mp h₂
  refine ⟨D.decision (active H) δ t τ j l m x S,fun u hu' => ?_,fun y hy ha' v hv' => ?_⟩
  · let M := exp (-(d*grain l))+exp (-(c*grain l))
    have hm : 0 ≤ M := by unfold M;positivity
    refine positive_test hn ht hz he hu' (fun G => hty m _ (ha G)) hm
      ((mul_le_mul_of_nonneg_right hS hm).trans hp'.1) ?_
    exact fun y hy ha' => joint_risk hv he hres hu (hh f h₁) hmix ha hrt (hn y hy) ha'
  exact (negative_test (δ:=δ) (hn y hy) ht hz he hy ha' hv' k m).trans hp'.2

end SIFS

end SimilarityDimension
