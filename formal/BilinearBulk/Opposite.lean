import BilinearBulk.Cut

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion

variable (A : Submodule K (Bi K V))
abbrev silenced (S : Finset V) := A ⊓ ⨅ x ∈ S, LinearMap.ker (test x)

lemma silenced_mono (S : Finset V) : silenced A S ≤ A := inf_le_left

lemma silenced_zero {B : Bi K V} {S : Finset V} (hb : B ∈ silenced A S)
    {x : V} (hx : x ∈ S) : B x = 0 :=
  (iInf₂_le x hx : (⨅ y ∈ S, LinearMap.ker (test (K:=K) y)) ≤ LinearMap.ker (test x)) hb.2

lemma silenced_add (S : Finset V) (x : V) :
    silenced A (insert x S) = silenced A S ⊓ LinearMap.ker (test x) := by
  ext B
  simp [silenced,Submodule.mem_iInf,or_imp,forall_and,and_comm,and_left_comm]

lemma disjoint_rows (ha : ∀ B ∈ A, ZeroDiag B)
    (S T : Finset V) (x : V) (hs : Submodule.span K (↑(insert x (S ∪ T)) : Set V) = ⊤) :
    Disjoint ((silenced A S).map (test x)) ((silenced A T).map (test x)) := by
  rw [disjoint_iff_inf_le]
  intro u hu
  obtain ⟨B,hB,rfl⟩ := hu.1
  obtain ⟨C,hC,e⟩ := hu.2
  have h : (⊤ : Submodule K V) ≤ LinearMap.ker (B x) := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro y hy
    change B x y = 0
    rcases mem_insert.mp hy with rfl|hy
    · exact ha B hB.1 y
    rcases mem_union.mp hy with hs|ht
    · rw [skew (ha B hB.1),silenced_zero A hB hs];simp
    change C x = B x at e
    rw [← e,skew (ha C hC.1),silenced_zero A hC ht]
    simp
  change B x = 0
  ext y
  exact h (show y ∈ (⊤ : Submodule K V) from trivial)

variable [FiniteDimensional K V]

theorem both_steps (ha : ∀ B ∈ A, ZeroDiag B)
    (S T : Finset V) (x : V) (hs : Submodule.span K (↑(insert x (S ∪ T)) : Set V) = ⊤) :
    finrank K (silenced A S) + finrank K (silenced A T) ≤
      finrank K (silenced A (insert x S)) + finrank K (silenced A (insert x T)) +
      finrank K (A.map (test x)) := by
  let C := (silenced A S).map (test x)
  let D := (silenced A T).map (test x)
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [(disjoint_rows A ha S T x hs).eq_bot,finrank_bot,add_zero] at h₁
  have h₂ : C ⊔ D ≤ A.map (test x) :=
    sup_le (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_left)
  have h : finrank K C + finrank K D ≤ finrank K (A.map (test x)) :=
    h₁.ge.trans (Submodule.finrank_mono h₂)
  have he (P : Finset V) :
      finrank K ((silenced A P).map (test x)) + finrank K (silenced A (insert x P)) =
      finrank K (silenced A P) := by
    rw [silenced_add]
    rw [FactorialThreshold.image_cost (K:=K) (V:=Bi K V) (W:=Dual K V) (test x) (silenced A P)]
  have hs' := he S
  have ht' := he T
  unfold C D at h
  omega


end BilinearBulk
end
