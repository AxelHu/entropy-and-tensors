import BiasCompression.Fibres

/-! Compression cost always dominates negative log zero probability. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {R X M N : Type*} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Finite X] [Finite M] [Finite N] (B : X →ₗ[R] M →ₗ[R] N)

theorem converse (U : Submodule R X) (V : Submodule R M) (L : Submodule R N)
    (h : ∀ x ∈ U, ∀ y ∈ V, B x y ∈ L) :
    ar B ≤ vol X - vol U + (vol M - vol V) + vol L := by
  classical
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite X
  letI (x : X) := Fintype.ofFinite (LinearMap.ker (B x))
  have aux (x : U) : Nat.card V ≤ Nat.card (B x.val).ker * Nat.card L := by
    let f := (B x.val).domRestrict V
    have h₁ : Nat.card f.ker ≤ Nat.card (B x.val).ker :=
      Nat.card_le_card_of_injective
        (fun z : f.ker => (⟨z.val.val,z.prop⟩ : (B x.val).ker))
        (fun _ _ a => Subtype.ext (Subtype.ext (congrArg (fun v : (B x.val).ker => v.val) a)))
    have h₂ : f.range ≤ L := by
      rintro _ ⟨v,rfl⟩
      exact h x.val x.prop v.val v.prop
    rw [f.ker.card_eq_card_quotient_mul_card,Nat.card_congr f.quotKerEquivRange.toEquiv]
    exact Nat.mul_le_mul h₁ (Nat.card_le_card_of_injective _ (Submodule.inclusion_injective h₂))
  have cmp : Nat.card U * Nat.card V ≤ Nat.card (zeros B) * Nat.card L := by
    have t := sum_le_sum (s:=univ) (fun x _ => aux x)
    rw [sum_const,card_univ,smul_eq_mul, ← Nat.card_eq_fintype_card,← sum_mul] at t
    refine t.trans (Nat.mul_le_mul_right _ ?_)
    rw [← Nat.card_congr (rows B),Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [Nat.card_eq_fintype_card]
    let emb : U ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
    change ∑ x : U, Fintype.card (B (emb x)).ker ≤ ∑ x : X, Fintype.card (B x).ker
    rw [← Finset.sum_map (f:=fun x => Fintype.card (B x).ker) univ emb]
    exact Finset.sum_le_sum_of_subset (subset_univ _)
  have hh : Real.log ((Nat.card U:ℝ) * Nat.card V) ≤
      Real.log ((Nat.card (zeros B) : ℝ) * Nat.card L) :=
    Real.log_le_log (mul_pos (pos _) (pos _)) (by exact_mod_cast cmp)
  rw [Real.log_mul (pos _).ne' (pos _).ne',Real.log_mul (pos _).ne' (pos _).ne'] at hh
  unfold ar vol
  linarith

#print axioms converse
end
end BiasCompression
