import BlockDescent.Contract

/-! One array simultaneously attains every weighted rectangular sample. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H C : Type*} [AddCommGroup H] [AddCommGroup C] {p q : ℕ}
    {ι : Type*} [Finite ι]
    {A B : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    [Finite H] [Finite C] [IsAddCyclic C]

theorem exact_samples (hp : 0 < p) (hq : 0 < q)
    {φ : ∀ i, Pencil H (A i) (B i) C}
    {S : ∀ i, Submodule ℤ (A i)} {T : ∀ i, Submodule ℤ (B i)}
    (opt : ∀ i, Best (φ i) p q (S i) (T i)) :
    ∃ b : ℕ, ∀ r ≥ b, ∀ n k : ℕ, p*r = n → q*r = k →
      ∃ w : Fin k → Fin n → H, ∀ i, Hits (φ i) (S i) (T i) w := by
  letI : ∀ i, Finite (A i ⧸ S i) := fun i => Finite.of_surjective _ (S i).mkQ_surjective
  letI : ∀ i, Finite (T i →ₗ[ℤ] C) := fun i => BiasCompression.hom_finite (T i) C
  obtain ⟨b,hb⟩ := simultaneous (fun i => contract (opt i).zero) hp hq
    (fun i => expanding (opt i))
  refine ⟨b,?_⟩
  rintro r hr _ _ rfl rfl
  obtain ⟨w,hw⟩ := hb r hr
  exact ⟨w,fun i => contracted_hits (hw i)⟩

end
end BlockDescent
