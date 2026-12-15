import BilinearExplosion.Minor

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable [FiniteDimensional K V] {T : Type} [AddCommGroup T]

lemma certify_rank (A : T → V →ₗ[K] X) (hA : ∀ x y, A (x+y) = A x + A y)
    (x : T) : ∃ f : T → K, Depth (finrank K (A x).range) f ∧ f x ≠ 0 ∧
      ∀ y, f y ≠ 0 → finrank K (A x).range ≤ finrank K (A y).range := by
  obtain ⟨L,R,he⟩ := minor_at (A x)
  refine ⟨fun z => (R.comp ((A z).comp L)).det,depth_det _ ?_,?_,fun y hy => minor_le _ L R hy⟩
  · intro u v
    rw [hA,LinearMap.add_comp,LinearMap.comp_add]
  dsimp only
  rw [he,LinearMap.det_id]
  exact one_ne_zero

/-- Every simultaneous vector of rank lower bounds that occurs at all
has probability at least two to the negative sum of those ranks. -/
theorem many_witnesses [Fintype T] (A : ι → T → V →ₗ[K] X)
    (hA : ∀ i x y, A i (x+y) = A i x + A i y) (S : Finset ι) (x : T) :
    Fintype.card T ≤ 2 ^ (∑ i ∈ S, finrank K (A i x).range) *
      #(univ.filter (fun z => ∀ i ∈ S, finrank K (A i x).range ≤ finrank K (A i z).range)) := by
  choose f hd hx hy using fun i => certify_rank (A i) (hA i) x
  have h := density (depth_prod S _ f hd) ⟨x,prod_ne_zero_iff.mpr fun i _ => hx i⟩
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro z hz
  have he := prod_ne_zero_iff.mp (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,fun i hi => hy i z (he i hi)⟩

end BilinearExplosion
end
