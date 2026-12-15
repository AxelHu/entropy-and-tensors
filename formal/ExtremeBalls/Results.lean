import ExtremeBalls.Refinement
import ExtremeBalls.Support
import ExtremeBalls.Peak

/-! The geometric lower bound, with genuine optimized improvements and a common closed-ball threshold, and the matching leading term of the upper bound. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

open ToleranceTrees

def target (d k : ℕ) := peak (d+1) k + k + crown (d+1) k

theorem geometry {d k : ℕ} (hk : 0 < k) (hd : 3 ≤ d) (h : k*(k+1)<d+1) :
    ∃ (W : Type) (_ : Fintype W) (p : W → Space (Fin d)),
      Fintype.card W = target d k ∧ Strong p ∧ AllExtreme p k ∧
        ∃ b, 0 < b ∧ Boundary (tolerance k (balls p b)) ∧
          ¬ Collapses (target d k - 2) (tolerance k (balls p b)) := by
  obtain ⟨n,l,hn,hl,rfl,he⟩ := peak_count hk hd h
  letI : Nonempty (Fin (n+l-1)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨W,hw,p,r,hc,hr,hp,_⟩ := configuration hn hk hl
  obtain ⟨q,hq,hs⟩ := generic p
  obtain ⟨u,hu,ht⟩ := hp.refine hr hq
  obtain ⟨b,hb,hb'⟩ := ht.boundary hu
  refine ⟨W,hw,q,hc.trans he,hs,ht.strict hu,b,hb,hb',boundary_lb hb' ?_⟩
  rw [hc,target,← he,count]
  omega

theorem eta_sandwich {d k : ℕ} (hk : 0 < k) (hd : 3 ≤ d) (h : k*(k+1)<d+1) :
    target d k ≤ ToleranceClocks.eta (d+1) (k+1) ∧
    ToleranceClocks.eta (d+1) (k+1) ≤ crown (d+1) k + (d+1+k).choose k * k := by
  obtain ⟨W,hw,p,hc,_,he,_⟩ := geometry hk hd h
  refine ⟨?_,eta_upper d k⟩
  have hu := upper he
  rwa [hc,finrank_euclideanSpace_fin] at hu

#print axioms geometry
#print axioms eta_sandwich

end ExtremeBalls
