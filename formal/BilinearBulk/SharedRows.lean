import BilinearBulk.Bundle

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [FiniteDimensional K V] [FiniteDimensional K X]

omit [FiniteDimensional K X] in
lemma complement_dim (f : V →ₗ[K] X) (D : Submodule K V) (h : IsCompl (LinearMap.ker f) D) :
    finrank K D = finrank K (LinearMap.range f) := by
  have a := Submodule.finrank_add_eq_of_isCompl h
  have b := f.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional K V] [FiniteDimensional K X] in
theorem extension {f g : V →ₗ[K] X} {D : Submodule K V}
    (h : IsCompl (LinearMap.ker f) D) (hz : restrictRows D g = 0) :
    LinearMap.range f ≤ LinearMap.range (f+g) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ LinearMap.ker f ⊔ D by rw [h.sup_eq_top];trivial)
  have z : g b = 0 := DFunLike.congr_fun hz ⟨b,hb⟩
  exact ⟨b,by rw [LinearMap.add_apply,z,add_zero,map_add,show f a = 0 from ha,zero_add]⟩

variable [Fintype ι] {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)]
variable (f : ∀ i, X →ₗ[K] (V →ₗ[K] W i)) (x : X)
variable (D : ι → Submodule K V)

abbrev observe := LinearMap.pi fun i => (restrictRows (D i)).comp (f i)

omit [FiniteDimensional K X] [∀ i, FiniteDimensional K (W i)] in
lemma stable (h : ∀ i, IsCompl (LinearMap.ker (f i x)) (D i))
    (hm : ∀ y, ∑ i, finrank K (LinearMap.range (f i y)) ≤
      ∑ i, finrank K (LinearMap.range (f i x))) (y : LinearMap.ker (observe f D))
    (i : ι) (z : V) : f i y.val z ∈ LinearMap.range (f i x) := by
  have inc (j : ι) : LinearMap.range (f j x) ≤ LinearMap.range (f j (x+y.val)) := by
    rw [map_add]
    exact extension (h j) (congrFun (show observe f D y.val = 0 from y.2) j)
  have a := all_tied (fun j => Submodule.finrank_mono (inc j)) (hm (x+y.val)) i
  have e := Submodule.eq_of_le_of_finrank_eq (inc i) a
  have p : f i (x+y.val) z ∈ LinearMap.range (f i x) := by rw [e];exact ⟨_,rfl⟩
  rw [map_add,LinearMap.add_apply] at p
  exact (Submodule.add_mem_iff_right _ (show f i x z ∈ LinearMap.range (f i x) from ⟨z,rfl⟩)).mp p

lemma stable_cost (h : ∀ i, IsCompl (LinearMap.ker (f i x)) (D i))
    (hm : ∀ y, ∑ i, finrank K (LinearMap.range (f i y)) ≤
      ∑ i, finrank K (LinearMap.range (f i x)))
    (i : ι) (hin : Injective (f i)) :
    finrank K (LinearMap.ker (observe f D)) ≤
      finrank K V * finrank K (LinearMap.range (f i x)) := by
  let T := LinearMap.ker (observe f D)
  have a := cut (T.map (f i)) ⊥ (LinearMap.range (f i x))
    (by rintro _ ⟨y,hy,rfl⟩ z; exact stable f x D h hm ⟨_,hy⟩ i z)
    (by intro g _ z hz;rw [show z = 0 from hz,map_zero])
  rw [finrank_bot,Nat.sub_zero] at a
  have e := FactorialThreshold.image_cost (K:=K) (V:=X) (W:=V →ₗ[K] W i) (f i) T
  rw [LinearMap.ker_eq_bot.mpr hin,inf_bot_eq,finrank_bot,add_zero] at e
  exact e.ge.trans a


end BilinearBulk
end
