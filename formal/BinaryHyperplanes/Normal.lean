import BinaryHyperplanes.Parity

/-! Normal forms of binary hyperplanes and their uniqueness. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
theorem hit (c : Dual K W) (nz : c ≠ 0) : ∃ e, c e = 1 := by
  by_contra! bad
  apply nz
  ext x
  exact (bit _).resolve_right (bad x)

theorem dimker (c : Dual K W) (nz : c ≠ 0) :
    finrank K (LinearMap.ker c) + 1 = finrank K W := by
  obtain ⟨e,h⟩ := hit c nz
  have s : Surjective c := by
    intro u
    rcases bit u with a|a
    · exact ⟨0,(map_zero c).trans a.symm⟩
    · exact ⟨e,h.trans a.symm⟩
  have p := c.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s] at p
  simpa only [finrank_top,finrank_self,add_comm] using p

theorem hyper_kernel (H : Submodule K W) (cod : finrank K H + 1 = finrank K W)
    (c : Dual K W) (nz : c ≠ 0) (h : ∀ x ∈ H, c x = 0) : LinearMap.ker c = H := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · exact fun x hx => LinearMap.mem_ker.mpr (h x hx)
  · exact Nat.add_right_cancel (cod.trans (dimker c nz).symm)

theorem normal (H : Submodule K W) (cod : finrank K H + 1 = finrank K W) :
    ∃ c : Dual K W, c ≠ 0 ∧ (∀ x, c x = 0 ↔ x ∈ H) ∧
      ∀ d : Dual K W, (∀ x ∈ H, d x = 0) → d = 0 ∨ d = c := by
  have nb : H.dualAnnihilator ≠ ⊥ := by
    intro h
    have g := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    rw [h,finrank_bot] at g
    omega
  obtain ⟨c,h,nz⟩ := (Submodule.ne_bot_iff _).mp nb
  have k := hyper_kernel H cod c nz ((Submodule.mem_dualAnnihilator c).mp h)
  refine ⟨c,nz,fun x => ?_,?_⟩
  · rw [← k]
    exact LinearMap.mem_ker.symm
  · intro d h
    by_cases n : d = 0
    · exact Or.inl n
    right
    ext x
    have g : d x = 0 ↔ c x = 0 := by
      rw [← LinearMap.mem_ker,← LinearMap.mem_ker,hyper_kernel H cod d n h,k]
    by_cases hz : d x = 0
    · exact hz.trans (g.mp hz).symm
    · exact ((bit _).resolve_left hz).trans ((bit _).resolve_left (mt g.mpr hz)).symm

omit [FiniteDimensional K V] in
theorem normal_of_map (f : V →ₗ[K] W) (inj : Injective f)
    (dim : finrank K V + 1 = finrank K W) :
    ∃ c : Dual K W, c ≠ 0 ∧ (∀ e, c e = 0 ↔ ∃ v, f v = e) ∧
      ∀ d : Dual K W, (∀ v, d (f v) = 0) → d = 0 ∨ d = c := by
  obtain ⟨c,nz,h,g⟩ := normal (LinearMap.range f)
    (by rw [LinearMap.finrank_range_of_inj inj]; exact dim)
  refine ⟨c,nz,h,fun d p => g d ?_⟩
  rintro _ ⟨v,rfl⟩
  exact p v
end BinaryHyperplanes
