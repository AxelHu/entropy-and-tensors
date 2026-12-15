import SimilarityDimension.RouteCost
import SimilarityOverlap.FiniteCharge

/-! Product extension by the independent observation randomness. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real AffineOverlap
variable {Ω R I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]

namespace Atlas
variable {D : Atlas Ω R I J} {s m : ℕ}

namespace Route
variable (P : D.Route s m)

open SimilarityOverlap
variable {Γ : Type*} [Fintype Γ] (ν : Law Γ) (hν : ∀ z, 0 < ν.p z)

def tree (h : ∀ z, 0 < ν.p z) : Tree (Ω × Γ) Ω where
  μ := indep D.μ ν
  pos x := mul_pos (D.pos x.1) (h x.2)
  key i x := P.key i x.1
  refines i j hij _ _ := P.refines i j hij _ _
  b := width I J
  arity i x := (card_le_card (t:=(Law.cell (P.key i) x.1).image (P.key (i+1))) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨z.1,mem_cell.mpr ((mem_cell (key:=fun z : Ω × Γ => P.key i z.1)).mp hz),rfl⟩)).trans
    ((P.cuts i).arity x.1)

lemma tree_cond (i : ℕ) (x : Ω × Γ) :
    (P.tree ν hν).cond i x = indep (post D.μ (P.key i) x.1) ν :=
  post_left D.μ ν (P.key i) ((P.tree ν hν).pos x)

lemma tree_H (i : ℕ) :
    (P.tree ν hν).μ.H ((P.tree ν hν).key i) = D.μ.H (P.key i) :=
  (maps_fst D.μ ν).entropy _

lemma tree_q (i : ℕ) (x : Ω × Γ) :
    (P.tree ν hν).q i x = prob (post D.μ (P.key i) x.1) (P.key (i+1)) (P.key (i+1) x.1) := by
  rw [Tree.q,Tree.share,P.tree_cond]
  exact (maps_fst _ _).prob_map _ _

lemma tree_expected (i : ℕ) (F : Ω → Ω → ℝ) :
    mean (P.tree ν hν).μ (fun x => (P.tree ν hν).avg i x (fun y => F x.1 y.1)) =
      (within D.μ (P.key i)).avg F := by
  unfold Tree.avg
  simp_rw [P.tree_cond]
  refine Eq.trans ?_ ((maps_fst D.μ ν (fun x => mean (post D.μ (P.key i) x) (F x))).trans ?_)
  · exact mean_eq _ fun x _ => maps_fst _ _ _
  simp only [Pairing.avg,within_weight,mean,mul_sum,mul_assoc]

lemma pay_fixed (j : ℕ) :
    mean (P.tree ν hν).μ ((P.tree ν hν).cost (2*j+1)) ≤ P.fixedCost j := by
  refine (mean_mono _ (g:=(P.tree ν hν).J (2*j+1)) fun x => ?_).trans_eq ?_
  · rw [Tree.J,Tree.cost]
    linarith [log_le_sub_one_of_pos ((P.tree ν hν).q_pos (2*j+1) x)]
  rw [Tree.mean_J,tree_H,tree_H,show 2*j+1+1=2*(j+1) by omega,P.even,P.odd]
  rfl

end Route
end Atlas

end SimilarityDimension
