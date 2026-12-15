import BilinearBulk.Projection

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [Fintype ι] [FiniteDimensional K V]
variable (U : ι → Submodule K (Dual K V)) (Y : Submodule K V)

omit [FiniteDimensional K V] in
theorem smaller_relations : narrowed U Y ≤ relations U := by
  intro x hx
  exact ⟨fun i => (hx.1 i).1,hx.2⟩

theorem hidden_size (i : ι) :
    finrank K (freeCost U Y i) ≤ finrank K (capInside U Y i) + finrank K (drop U i) := by
  let P : (ι → Dual K V) →ₗ[K] Dual K V := LinearMap.proj i
  have h₁ : (freeCost U Y i).map P ≤ capInside U Y i := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(hx.1.1 i).1,?_⟩
    change x i ∈ Y.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    exact DFunLike.congr_fun (show probe Y i x = 0 from hx.2) ⟨y,hy⟩
  have h₂ : freeCost U Y i ⊓ LinearMap.ker P ≤ drop U i :=
    inf_le_inf (inf_le_left.trans (smaller_relations U Y)) le_rfl
  rw [← FactorialThreshold.image_cost (K:=K) (V:=ι → Dual K V) (W:=Dual K V) P
    (freeCost U Y i)]
  exact Nat.add_le_add (Submodule.finrank_mono h₁) (Submodule.finrank_mono h₂)

theorem shown_size (i : ι) :
    finrank K (view U Y i) ≤ cod (joined U Y) := by
  have h₁ : view U Y i ≤ (joined U Y).dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    have h : x i ∈ ((joined U Y).map Y.subtype).dualAnnihilator := (hx.1 i).2
    rw [Submodule.mem_dualAnnihilator] at h
    exact h _ ⟨_,hy,rfl⟩
  have a := Submodule.finrank_mono h₁
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (joined U Y)
  unfold cod
  omega

theorem total_size (i : ι) :
    finrank K (view U Y i) + finrank K (freeCost U Y i) ≤ finrank K (relations U) := by
  have e := FactorialThreshold.image_cost (K:=K) (V:=ι → Dual K V)
    (W:=Dual K Y) (probe Y i) (narrowed U Y)
  exact e.le.trans (Submodule.finrank_mono (smaller_relations U Y))


end BilinearBulk
end
