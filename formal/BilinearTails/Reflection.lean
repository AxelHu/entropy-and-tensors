import BilinearTails.Index

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion
variable [FiniteDimensional K V]

theorem codim_ann (C : V →ₗ[K] X) :
    finrank K (LinearMap.ker C).dualAnnihilator = finrank K (LinearMap.range C) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker C)
  have j := C.finrank_range_add_finrank_ker
  omega

theorem skew_image {B : Bi K V} (ha : ZeroDiag B) :
    LinearMap.range B = (LinearMap.ker B).dualAnnihilator := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (codim_ann B).symm
  rintro _ ⟨y,rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro x hx
  rw [skew ha, show B x = 0 from hx]
  simp

theorem row_le {C : V →ₗ[K] X} {B : Bi K V}
    (ha : ZeroDiag B) (hk : LinearMap.ker B ≤ LinearMap.ker C) :
    (LinearMap.ker C).dualAnnihilator ≤ LinearMap.range B := by
  rw [skew_image ha]
  intro g hg
  rw [Submodule.mem_dualAnnihilator] at hg ⊢
  exact fun x hx => hg x (hk hx)

/-- A map factoring through a skew form takes at most half its rank
if the row space of that map vanishes in the quotient. -/
theorem half_rank {C : V →ₗ[K] X} {B : Bi K V}
    (ha : ZeroDiag B)
    (hz : ∀ x, B x ∈ (LinearMap.ker C).dualAnnihilator → C x = 0) :
    2 * finrank K (LinearMap.range C) ≤ rk B := by
  have hk : LinearMap.ker B ≤ LinearMap.ker C := by
    intro x hx
    apply hz
    rw [show B x = 0 from hx]
    exact Submodule.zero_mem _
  have hs : (LinearMap.ker C).dualAnnihilator ≤ (LinearMap.ker C).map B := by
    intro g hg
    obtain ⟨x,rfl⟩ := row_le ha hk hg
    exact ⟨x,hz x hg,rfl⟩
  have ht := FactorialThreshold.image_cost B (LinearMap.ker C)
  rw [inf_eq_right.mpr hk] at ht
  have hu := Submodule.finrank_mono hs
  rw [codim_ann] at hu
  have hv := B.finrank_range_add_finrank_ker
  have hw := C.finrank_range_add_finrank_ker
  unfold rk
  rw [two_mul]
  apply Nat.le_of_add_le_add_right (b:=finrank K (LinearMap.ker B))
  rw [add_assoc,hv,← hw]
  exact Nat.add_le_add_left ((Nat.add_le_add_right hu _).trans_eq ht) _

end BilinearTails
end
