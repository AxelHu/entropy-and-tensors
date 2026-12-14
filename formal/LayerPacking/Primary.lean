import LayerPacking.Step

/-! Codimension has integral length on primary groups. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

lemma integral_vol [Finite X] (hp : p.Prime) (hX : Primary p X) :
    ∃ k : ℕ, vol X = k * Real.log p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h : IsPGroup p (Multiplicative X) := by
    intro x
    obtain ⟨k,hk⟩ := hX x.toAdd
    exact ⟨k,congrArg Multiplicative.ofAdd hk⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp h
  change Nat.card X = p^k at hk
  exact ⟨k,by rw [vol,hk,Nat.cast_pow,Real.log_pow]⟩

lemma integral_cod [Finite X] (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) :
    ∃ k : ℕ, cod p U = k := by
  have hU : Primary p U := by
    intro x
    obtain ⟨k,hk⟩ := hX x
    exact ⟨k,Subtype.ext hk⟩
  obtain ⟨k,hk⟩ := integral_vol hp hX
  obtain ⟨j,hj⟩ := integral_vol hp hU
  have h : (j:ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ (lg_pos hp)
    rw [←hk,←hj]
    simpa only [vol_top] using mono (le_top (a:=U))
  refine ⟨k-j,?_⟩
  rw [cod,hk,hj,Nat.cast_sub (by exact_mod_cast h), ←sub_mul,mul_div_cancel_right₀ _ (lg_pos hp).ne']

end
end LayerPacking
