import BilinearBulk.Levels

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [FiniteDimensional K V]
variable (A : Submodule K (Bi K V)) (G : V →ₗ[K] V)
variable (ht : ∀ B ∈ A, ∀ x y, B (G y) = 0 → B x y = 0)

include ht in
lemma twist_test (S : Finset V) (x : V) :
    finrank K ((silenced A S).map (BilinearExplosion.test x)) +
      finrank K (Submodule.span K (S : Set V)) ≤ finrank K V := by
  let D := Submodule.span K (S : Set V)
  let E := D.comap G
  have h : (silenced A S).map (BilinearExplosion.test x) ≤ E.dualAnnihilator := by
    rintro _ ⟨B,hB,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    have hu : D ≤ LinearMap.ker B := by
      apply Submodule.span_le.mpr
      intro z hz
      exact silenced_zero A hB hz
    exact ht B hB.1 x y (hu hy)
  have a := Submodule.finrank_mono h
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq E
  have u := (D.mkQ.comp G).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at u
  have c := (LinearMap.range (D.mkQ.comp G)).finrank_le
  have z := D.finrank_quotient_add_finrank
  change _ + finrank K D ≤ _
  unfold E at *
  omega

include ht in
lemma twist_flag (S : Finset V) (hs : LinearIndepOn K (id : V → V) (S : Set V)) :
    2*finrank K A + #S * #S ≤
      2*finrank K (silenced A S) + (2*finrank K V+1) * #S := by
  induction S using Finset.induction_on with
  | empty =>
    have e : silenced A ∅ = A := by ext;simp [silenced]
    rw [e];simp
  | @insert x S hx ih =>
    have hu := hs.mono (show (↑S : Set V) ⊆ ↑(insert x S) by simp)
    have he : finrank K (Submodule.span K (S : Set V)) = #S := by
      have hj : LinearIndependent K ((↑) : (↥S) → V) := hu
      rw [← Fintype.card_coe S,← finrank_span_eq_card hj]
      rw [show Set.range ((↑) : (↥S) → V) = (S : Set V) from Subtype.range_coe]
    have hp := twist_test A G ht S x
    rw [he] at hp
    have hf := FactorialThreshold.image_cost (K:=K) (V:=Bi K V) (W:=Dual K V)
      (BilinearExplosion.test x) (silenced A S)
    rw [card_insert_of_notMem hx,silenced_add]
    nlinarith only [ih hu,hf,hp]

include ht in
/-- Uniform dimension bound for spaces satisfying a one-sided
transpose equation; even a singular twisting map suffices. -/
theorem twist :
    2*finrank K A ≤ finrank K V*(finrank K V+1) := by
  let emp := linearIndepOn_empty K (id : V → V)
  let T := emp.extend (Set.empty_subset Set.univ)
  have hs : LinearIndepOn K id T := emp.linearIndepOn_extend (Set.empty_subset Set.univ)
  have hu : (Set.univ : Set V) ⊆ (Submodule.span K T : Set V) :=
    emp.subset_span_extend (Set.empty_subset Set.univ)
  have h := twist_flag A G ht T.toFinset (by rwa [Set.coe_toFinset])
  have z : silenced A T.toFinset = ⊥ := by
    apply eq_bot_iff.mpr
    intro B hB
    have a : Submodule.span K T ≤ LinearMap.ker B := by
      apply Submodule.span_le.mpr
      intro y hy
      exact silenced_zero A hB (Set.mem_toFinset.mpr hy)
    change B = 0
    apply LinearMap.ext
    intro x
    exact a (hu (Set.mem_univ x))
  have hc : #T.toFinset = finrank K V := by
    rw [Set.toFinset_card,finrank_eq_card_basis (Basis.extend emp)]
  rw [hc,z,finrank_bot] at h
  nlinarith only [h]


end BilinearBulk
end
