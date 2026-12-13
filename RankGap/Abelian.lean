import RankGap.Cone

/-! # The witness is an actual abelian coset profile -/
namespace RankGap
noncomputable section

/-- For a uniform element of a finite abelian group, the joint entropy
of the cosets at U is the binary logarithm of this index. -/
def abRank {G : Type*} [AddCommGroup G] (N : Point → AddSubgroup G) : Profile :=
  fun U => Real.logb 2 (⨅ i ∈ U, N i).index

def observerKernel (i : Point) : AddSubgroup Sample := (observe {i}).ker

lemma joint_kernel (U : Finset Point) :
    (⨅ i ∈ U, observerKernel i) = (observe U).ker := by
  ext x
  simp [observerKernel, observe, AddSubgroup.mem_iInf,
    AddMonoidHom.mem_ker, funext_iff]

theorem abelian_witness : abRank observerKernel = h4 := by
  funext U
  rw [abRank, joint_kernel, AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (observe U)).toEquiv]
  rfl

universe u v

/-- A finite abelian coset entropy vector is outside the closed mixed
linear cone, even allowing division rings in arbitrary fixed universes. -/
theorem abelian_separation :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (N : Point → AddSubgroup G),
      Fintype.card G = 64 ∧ abRank N ∉ mixedCone.{u,v} := by
  refine ⟨Sample, inferInstance, inferInstance, observerKernel, ?_, ?_⟩
  · simp [Sample, ZMod.card]
  · rw [abelian_witness]
    exact separation

end
end RankGap
