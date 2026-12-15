import ExactTuza.Tuza
import ExtremeBalls.Results
import ExtremeBalls.Abstract

/-! Tolerant Helly, collapsibility and trimmed optimization: the Euclidean examples have exactly the extremal size. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

open ToleranceTrees ToleranceClocks

variable {d k : ℕ}

lemma eta_target (hk : 2 ≤ k) (hd : threshold k ≤ d+1) :
    eta (d+1) (k+1) = target d k := eta_eq hk hd

theorem exact_geometry (hk : 2 ≤ k) (hd : threshold k ≤ d+1) :
    ∃ (W : Type) (_ : Fintype W) (p : W → Space (Fin d)),
      Fintype.card W = eta (d+1) (k+1) ∧ Strong p ∧ AllExtreme p k ∧
        ∃ b, 0 < b ∧ Boundary (tolerance k (balls p b)) ∧
          ¬ Collapses (eta (d+1) (k+1) - 2) (tolerance k (balls p b)) := by
  rw [eta_target hk hd]
  have h := ready hk hd
  have hp := h.ap
  exact geometry (by omega) (by omega) h.room

theorem convex_bound {V E : Type} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Family V} {C : V → Set E} (h : Realizes C K)
    (hr : Module.finrank ℝ E = d) (hk : 2 ≤ k) (hd : threshold k ≤ d+1) :
    Collapses (target d k - 1) (tolerance k K) := by
  have ht := convex_tolerance h k
  rwa [hr,eta_target hk hd] at ht

theorem extreme_bound {W : Type} [Fintype W] {p : W → Space (Fin d)}
    (h : AllExtreme p k) (hk : 2 ≤ k) (hd : threshold k ≤ d+1) :
    Fintype.card W ≤ target d k := by
  have hu := upper h
  rwa [finrank_euclideanSpace_fin,eta_target hk hd] at hu

theorem monotone_bound {W : Type} [DecidableEq W] {Γ : Type*} [LinearOrder Γ]
    {S L : Finset W} {g : Finset W → Γ} {u : Γ}
    (hg : Monotone g) (hs : Small g (d+1)) (h : Drops g S L u k)
    (hk : 2 ≤ k) (hd : threshold k ≤ d+1) : #L ≤ target d k := by
  rw [← eta_target hk hd]
  exact abstract_upper hg hs h

#print axioms exact_geometry
#print axioms convex_bound
#print axioms extreme_bound
#print axioms monotone_bound

end ExactTuza
