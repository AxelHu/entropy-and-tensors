import BilinearExplosion.Packing

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable [FiniteDimensional K V] [Nonempty ι] {C : Bi K V}

omit [FiniteDimensional K V] in
lemma full_kernel {U Z : Submodule K V} (hu : U ⊔ Z = ⊤)
    (hU : ∀ x ∈ U, ∀ y ∈ U, C x y = 0)
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, C x y = 0) :
    U ⊓ Z ≤ LinearMap.ker C := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  ext y
  have hy : y ∈ U ⊔ Z := by rw [hu]; trivial
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add,hU x hx.1 a ha,hZ x hx.2 b hb,zero_add]
  rfl

omit [FiniteDimensional K V] in
lemma primal_detect (hc : ZeroDiag C)
    (U : ι → Submodule K V) (Z : Submodule K V)
    (hu : ∀ i, U i ⊔ Z = ⊤)
    (hz : Z ≤ ⨆ i, U i ⊓ Z)
    (hU : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, C x y = 0)
    (hZ : pull Z.subtype C = 0) : C = 0 := by
  have h0 : Z ≤ LinearMap.ker C := by
    refine hz.trans (iSup_le fun i => full_kernel (hu i) (hU i) ?_)
    intro x hx y hy
    exact congrArg (fun D : Bi K Z => D ⟨x,hx⟩ ⟨y,hy⟩) hZ
  let i := Classical.arbitrary ι
  have h1 : U i ≤ LinearMap.ker C := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    have hy : y ∈ U i ⊔ Z := by rw [hu]; trivial
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,hU i x hx a ha,skew hc x b,LinearMap.mem_ker.mp (h0 hb)]
    simp
  exact LinearMap.ker_eq_top.mp (top_le_iff.mp ((hu i) ▸ sup_le h1 h0))

theorem primal_witness (A : Submodule K (Bi K V)) (hA : ∀ C ∈ A, ZeroDiag C)
    (U : ι → Submodule K V) (Z : Submodule K V)
    (hu : ∀ i, U i ⊔ Z = ⊤)
    (hz : Z ≤ ⨆ i, U i ⊓ Z)
    (hU : ∀ C ∈ A, ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, C x y = 0) :
    ∃ C ∈ A, 2*finrank K A ≤ finrank K Z * rk C := by
  let f := pull Z.subtype
  have he : A ⊓ LinearMap.ker f = ⊥ := by
    apply le_bot_iff.mp
    intro C hc
    rw [Submodule.mem_bot]
    exact primal_detect (hA C hc.1) U Z hu hz (hU C hc.1) hc.2
  have h0 := cost_one (K := K) (T := Bi K V) (X := Z) f A
  rw [he,finrank_bot,add_zero] at h0
  obtain ⟨_,⟨C,hC,rfl⟩,hr⟩ := pick_rank (A.map f) 0
    (by rintro _ ⟨D,hD,rfl⟩; exact fun x => hA D hD x) (by simp [ZeroDiag])
  rw [h0,zero_add] at hr
  exact ⟨C,hC,hr.trans (Nat.mul_le_mul_left _ (pull_rank _ _))⟩

end BilinearExplosion
end
