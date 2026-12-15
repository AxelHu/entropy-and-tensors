import BilinearBulk.Shearer

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [FiniteDimensional K V]

lemma spanning_pair (S : Set V) :
    ∃ D W : Finset V, (↑D : Set V) ⊆ S ∧ D ⊆ W ∧ #W = finrank K V ∧
      Submodule.span K (↑W : Set V) = ⊤ ∧ finrank K (Submodule.span K S) ≤ #D := by
  let h := linearIndepOn_empty K (id : V → V)
  let T := h.extend (Set.empty_subset S)
  have a : T ⊆ S := h.extend_subset (Set.empty_subset S)
  have b : LinearIndepOn K id T := h.linearIndepOn_extend (Set.empty_subset S)
  let U := b.extend (Set.subset_univ T)
  have c : T ⊆ U := b.subset_extend (Set.subset_univ T)
  have d : Submodule.span K S ≤ Submodule.span K T :=
    Submodule.span_le.mpr (h.subset_span_extend (Set.empty_subset S))
  have he : (Set.univ : Set V) ⊆ (Submodule.span K U : Set V) :=
    b.subset_span_extend (Set.subset_univ T)
  refine ⟨T.toFinset,U.toFinset,by simpa using a,by simpa using c,?_,?_,?_⟩
  · rw [Set.toFinset_card,finrank_eq_card_basis (Basis.extend b)]
  · rw [Set.coe_toFinset]
    exact top_unique (fun x _ => he (Set.mem_univ x))
  exact (Submodule.finrank_mono d).trans (finrank_span_le_card T)

variable (A : Submodule K (Bi K V))
abbrev level (j : ℕ) := {x : V | finrank K (A.map (BilinearExplosion.test x)) ≤ j}

theorem level_price (ha : ∀ B ∈ A, ZeroDiag B) (j : ℕ) :
    2*finrank K A + finrank K (Submodule.span K (level A j)) * finrank K V ≤
       finrank K V * finrank K V + finrank K V * j := by
  obtain ⟨D,W,hD,hW,hm,hs,hu⟩ := spanning_pair (K:=K) (level A j)
  let f := fun x => finrank K (A.map (BilinearExplosion.test x))
  have hx : ∀ x, f x ≤ finrank K V := by
    intro x
    have a := (A.map (BilinearExplosion.test x)).finrank_le
    simpa [f] using a
  have h₁ := sum_le_card_nsmul D f j (fun _ hy => hD hy)
  have h₂ := sum_le_card_nsmul (W\D) f (finrank K V) (fun _ _ => hx _)
  rw [smul_eq_mul] at h₁
  rw [smul_eq_mul,card_sdiff_of_subset hW,hm] at h₂
  have hp : 2*finrank K A ≤ ∑ x ∈ W, f x := shearer A ha W hs
  rw [← sum_sdiff hW] at hp
  have hu' := card_le_card hW
  rw [hm] at hu'
  have eq := congrArg (· * finrank K V) (Nat.sub_add_cancel hu')
  dsimp at eq
  rw [add_mul] at eq
  linarith only [h₁,h₂,hp,eq,Nat.mul_le_mul_right j hu',Nat.mul_le_mul_right (finrank K V) hu]


end BilinearBulk
end
