import BiasSpectrum.Operations

/-! The dual of uniform lifting simply extends by zero on characters
that do not descend. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

variable {B : Type} [AddCommGroup B] {π : A →+ B}

lemma descends (hπ : Function.Surjective π) (χ : AddChar A ℂ) :
    (∃ ψ : AddChar B ℂ, ψ.compAddMonoidHom π = χ) ↔ π.ker ≤ charKernel χ := by
  constructor
  · rintro ⟨ψ,rfl⟩ x hx
    exact (congrArg ψ (show π x = 0 from hx)).trans ψ.map_zero_eq_one
  intro h
  let d := Function.surjInv hπ
  have hd : ∀ b, π (d b) = b := Function.surjInv_eq hπ
  have he : ∀ a b, π a = π b → χ a = χ b := by
    intro a b e
    have h' : χ (a-b) = 1 := h (show a-b ∈ π.ker by rw [AddMonoidHom.mem_ker,map_sub,e,sub_self])
    rw [show a = a-b+b by abel,χ.map_add_eq_mul,h',one_mul]
  let ψ : AddChar B ℂ := {
    toFun := fun b => χ (d b)
    map_zero_eq_one' := (he (d 0) 0 ((hd 0).trans (map_zero π).symm)).trans χ.map_zero_eq_one
    map_add_eq_mul' := fun x y => (he _ (d x + d y)
      (by rw [hd,map_add,hd,hd])).trans (χ.map_add_eq_mul _ _) }
  exact ⟨ψ,by ext a;exact he (d (π a)) a (hd _)⟩

def liftLaw (π : A →+ B) (μ : Law B) : Law A :=
  fun χ => if h : ∃ ψ : AddChar B ℂ, ψ.compAddMonoidHom π = χ then μ h.choose else 0

lemma liftLaw_continuous (π : A →+ B) : Continuous (liftLaw π) := by
  apply continuous_pi
  intro χ
  by_cases h : ∃ ψ : AddChar B ℂ, ψ.compAddMonoidHom π = χ
  · simp only [liftLaw,dif_pos h];exact continuous_apply _
  · simp only [liftLaw,dif_neg h];exact continuous_const

lemma liftLaw_left (hπ : Function.Surjective π) (μ : Law B) :
    forward π (liftLaw π μ) = μ := by
  funext χ
  have he : ∃ ψ : AddChar B ℂ, ψ.compAddMonoidHom π = χ.compAddMonoidHom π := ⟨χ,rfl⟩
  simp only [forward,liftLaw,dif_pos he]
  exact congrArg μ (AddChar.compAddMonoidHom_injective_left π hπ he.choose_spec)

lemma liftLaw_injective (hπ : Function.Surjective π) : Function.Injective (liftLaw π) :=
  Function.LeftInverse.injective (liftLaw_left hπ)

lemma liftLaw_project (hπ : Function.Surjective π) (μ : Law A) (χ : AddChar A ℂ) :
    liftLaw π (forward π μ) χ = if π.ker ≤ charKernel χ then μ χ else 0 := by
  by_cases h : π.ker ≤ charKernel χ
  · have he := (descends hπ χ).mpr h
    simp only [liftLaw,dif_pos he,forward,he.choose_spec,if_pos h]
  · have he := (descends hπ χ).not.mpr h
    simp only [liftLaw,dif_neg he,if_neg h]

lemma liftLaw_stable (hπ : Function.Surjective π) {μ : Law A} (h : π.ker ≤ stabilizer μ) :
    liftLaw π (forward π μ) = μ := by
  funext χ
  rw [liftLaw_project hπ]
  by_cases he : μ χ = 0
  · simp [he]
  · exact if_pos (fun _ ha => (h ha) χ he)

lemma forward_stabilizer (π : A →+ B) (μ : Law A) :
    (stabilizer μ).map π ≤ stabilizer (forward π μ) := by
  rintro _ ⟨x,hx,rfl⟩ χ hc
  exact hx (χ.compAddMonoidHom π) hc

#print axioms liftLaw_stable

end
end BiasSpectrum
