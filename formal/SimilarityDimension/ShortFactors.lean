import SimilarityDimension.CommuteSide

/-! Finite-state spelling of a rotation word by one terminal state and one small correction per letter. -/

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

open scoped commutatorElement
open Metric Filter Topology


lemma short_factors {a : ℝ} (ha : 0 < a) :
    ∃ (R : Set (Spin E)), R.Finite ∧ ∃ f : A × R → Spin E,
      (∀ i, f i ∈ D.K ∧ ‖depart (f i)‖ ≤ a) ∧
      ∀ x : List A, ∃ p : R, ∃ w : List (A × R),
        w.length = x.length ∧ D.rot x = p.val * (w.map f).prod := by
  obtain ⟨t,ht,hf,ho⟩ := D.K_closed.isCompact.finite_cover_balls ha
  let R := insert (1:Spin E) t
  have hr : R ⊆ D.K := Set.insert_subset D.K.one_mem ht
  let u (i : A × R) := D.U i.1 * i.2.val
  have hu (i : A × R) : u i ∈ D.K := D.K.mul_mem (D.U_mem _) (hr i.2.property)
  have ht' (i : A × R) : ∃ p : R, dist (u i) p.val < a := by
    obtain ⟨v,hv,h⟩ := Set.mem_iUnion₂.mp (ho (hu i))
    exact ⟨⟨v,Set.mem_insert_of_mem _ hv⟩,mem_ball.mp h⟩
  choose p hp using ht'
  let f (i : A × R) := (p i).val⁻¹*u i
  refine ⟨R,hf.insert _,f,fun i => ⟨D.K.mul_mem (D.K.inv_mem (hr (p i).property)) (hu i),?_⟩,?_⟩
  · unfold f
    rw [depart_norm,←spin_dist_left (p i).val,←mul_assoc,mul_inv_cancel,one_mul,mul_one]
    exact (hp i).le
  intro x
  induction x with
  | nil => exact ⟨⟨1,Set.mem_insert _ _⟩,[],rfl,by simp [rot]⟩
  | cons a x ih =>
    obtain ⟨r,w,hw,hx⟩ := ih
    refine ⟨p (a,r),(a,r)::w,by simp [hw],?_⟩
    simp [rot,hx,f,u,mul_assoc]

end SIFS

end SimilarityDimension
