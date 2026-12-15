import BilinearMoments.Sites

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve

variable [Fintype ι] (U : Option ι → Submodule K (Dual K V))

def assemble : Stack K V (Option ι) →ₗ[K] V →ₗ[K] V →ₗ[K] (ι → K) where
  toFun F := {
    toFun v := LinearMap.pi fun i => bil (F (some i)) v
    map_add' v w := by ext; simp [map_add]
    map_smul' a v := by ext; simp [map_smul] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sum_drop {F : Stack K V (Option ι)} (h : F ∈ exterior U) (v : V) :
    lineSum (assemble F v) = -bil (F none) v := by
  apply LinearMap.ext
  intro w
  have ht := h.1 v w
  rw [Fintype.sum_option] at ht
  rw [lineSum,LinearMap.sum_apply,LinearMap.sum_apply]
  exact eq_neg_of_add_eq_zero_right ht

theorem assembles : Compatible (ordinary U) ((exterior U).map assemble) := by
  rintro _ ⟨F,hF,rfl⟩ v
  constructor
  · exact ⟨by rw [sum_drop U hF]; exact (U none).neg_mem (hF.2 none v),
      fun i => hF.2 (some i) v⟩
  funext i
  exact (F (some i)).map_eq_zero_of_eq ![v,v] (i:=0) (j:=1) rfl zero_ne_one

lemma assemble_rank : finrank K ((exterior U).map assemble) = finrank K (exterior U) := by
  rw [←LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro u v he
  let F := u.val - v.val
  have hf : F ∈ exterior U := (exterior U).sub_mem u.property v.property
  have hz : assemble F = 0 := by unfold F; rw [map_sub]; exact sub_eq_zero.mpr he
  apply Subtype.ext
  apply sub_eq_zero.mp
  change F = 0
  funext i
  apply ext2
  intro x y
  cases i with
  | none =>
    have h₀ := sum_drop U hf x
    rw [hz,LinearMap.zero_apply,map_zero,eq_comm,neg_eq_zero] at h₀
    exact congrArg (fun h : Dual K V => h y) h₀
  | some i =>
    exact congrArg (fun h : V →ₗ[K] V →ₗ[K] (ι → K) => h x y i) hz


end BilinearMoments
end
