import SimilarityDimension.Full

/-! A compact covering on the unit sphere of affine displacements. -/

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

theorem orbit_frame (h : D.Full) (x : E) :
    ∃ (b : ℕ) (δ : ℝ), 0 < δ ∧ ∀ p : Param E, ‖p‖ = 1 →
      ∃ n ≤ b, ∃ w : W A n, δ ≤ ‖evalAt (D.F w x) p‖ := by
  let U (q : (Σ n : ℕ, W A n) × ℕ) :=
    {p : Param E | 1/((q.2:ℝ)+1) < ‖evalAt (D.F q.1.2 x) p‖}
  have ho q : IsOpen (U q) := by
    refine isOpen_lt continuous_const (Continuous.norm ?_)
    unfold evalAt
    fun_prop
  have hc : Sphere (Param E) ⊆ ⋃ q, U q := by
    intro p hp
    have hn : ‖p‖ = 1 := unit_norm ⟨p,hp⟩
    obtain ⟨n,w,hw⟩ := D.moving_orbit h x p (norm_pos_iff.mp (hn ▸ zero_lt_one))
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hw
    exact Set.mem_iUnion.mpr ⟨(⟨n,w⟩,k),hk⟩
  obtain ⟨t,ht⟩ := (isCompact_sphere (0:Param E) 1).elim_finite_subcover U ho hc
  refine ⟨t.sup (fun q => q.1.1),1/((t.sup Prod.snd:ℕ)+1:ℝ),by positivity,fun p hp => ?_⟩
  obtain ⟨q,hq,he⟩ := Set.mem_iUnion₂.mp (ht (by simp [hp] : p ∈ Sphere (Param E)))
  refine ⟨q.1.1,le_sup (f:=fun q => q.1.1) hq,q.1.2,le_trans ?_ (le_of_lt he)⟩
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr (le_sup (f:=Prod.snd) hq)) _)

omit [FiniteDimensional ℝ E] in
lemma repeat_at (a : A) (x : E) (hx : D.letter a x = x) (n : ℕ) :
    D.F (fun _ : Fin n => a) x = x ∧ D.L (fun _ : Fin n => a) = D.r a ^ n := by
  rw [F,B,L,O,←D.act]
  induction n with
  | zero => simp [rat]
  | succ n ih => simp only [List.ofFn_succ,List.foldr_cons,rat,ih.1,hx,ih.2,pow_succ',
      and_self]


end SIFS

end SimilarityDimension
