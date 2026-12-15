import BilinearBulk.Channel

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [Fintype ι] [FiniteDimensional K V]
variable (U : ι → Submodule K (Dual K V)) (Y : Submodule K V)
variable (A : Submodule K (ι → Bi K V))

abbrev mute := A ⊓ LinearMap.ker (contract Y)
abbrev muteSite (i : ι) := (mute Y A).map (LinearMap.proj i)
abbrev meet (i : ι) := finrank K (capInside U Y i)

lemma Fits.silent (hp : Fits U Y A) (i : ι) :
    2 * finrank K (muteSite Y A i) + meet U Y i ≤ (meet U Y i)^2 := by
  rw [sq]
  refine support_cap (muteSite Y A i) (capInside U Y i) ?_ ?_
  · rintro _ ⟨B,hB,rfl⟩
    exact hp.alt B hB.1 i
  rintro _ ⟨B,hB,rfl⟩ x
  refine ⟨hp.site B hB.1 i x,?_⟩
  change B i x ∈ Y.dualAnnihilator
  rw [Submodule.mem_dualAnnihilator]
  intro y hy
  have h := DFunLike.congr_fun (show contract Y B = 0 from hB.2) ⟨y,hy⟩
  have e : B i y = 0 := congrFun h i
  rw [skew (hp.alt B hB.1 i),e]
  simp

omit [FiniteDimensional K V] in
lemma bound_sum [FiniteDimensional K X] (M : Submodule K (ι → X)) (E : ι → Submodule K X)
    (h : M ≤ family E) : finrank K M ≤ ∑ i, finrank K (E i) := by
  have e := Submodule.finrank_mono h
  rwa [(fibEquiv E).finrank_eq,finrank_pi_fintype] at e

lemma Fits.mute_cost (hp : Fits U Y A) :
    2 * finrank K (mute Y A) + ∑ i, meet U Y i ≤ ∑ i, (meet U Y i)^2 := by
  have h : mute Y A ≤ family (K:=K) (X:=Bi K V) (muteSite Y A) := by
    intro B hB i
    exact ⟨_,hB,rfl⟩
  have e := bound_sum (K:=K) (X:=Bi K V) (mute Y A) (muteSite Y A) h
  have s := sum_le_sum (s:=univ) (fun i _ => hp.silent U Y A i)
  rw [sum_add_distrib,← mul_sum] at s
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ e) _) s

lemma total_cost : finrank K (read Y A) + finrank K (mute Y A) = finrank K A := by
  rw [← FactorialThreshold.image_cost (K:=K) (V:=ι → Bi K V) (W:=Y →ₗ[K] (ι → Dual K V))
    (contract Y) A]


end BilinearBulk
end
