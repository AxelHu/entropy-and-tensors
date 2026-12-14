import LayerPacking.Profile

/-! It suffices to annihilate the two restricted radicals, not the full rows. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite W]

lemma restricted_pencil
    {U U' : Submodule ℤ X} {V V' : Submodule ℤ Y} {D : Pair X Y W}
    (hx : U' ≤ U) (hy : V' ≤ V) (h₁ : ∀ x ∈ U', ∀ y ∈ V, D x y = 0)
    (h₂ : ∀ y ∈ V', ∀ x ∈ U, D x y = 0)
    (A : Pair X Y W) :
    weight p U V D + 2 * weight p U' V' A ≤ weight p U V A + weight p U V (A+D) := by
  haveI := hom_finite Y W
  let L := vanish W V
  have hl : grow U L D ≤ vanish W V' := by
    apply sup_le
    · exact fun f hf y h => hf y (hy h)
    · rintro _ ⟨x,hx',rfl⟩ y h
      exact h₂ y h x hx'
  have hk : U' ≤ cut U L D := by
    apply le_inf hx
    intro x h
    change D x ∈ L
    exact h₁ x h
  have h' : rk U' (vanish W V') A ≤ rk (cut U L D) (grow U L D) A := by
    apply le_trans (b:=rk U' (grow U L D) A)
    · rw [rk_ker,rk_ker]
      exact sub_le_sub_left (mono (inf_le_inf_left _ (comap_mono hl))) _
    · rw [rk,rk]
      exact sub_le_sub (mono (sup_le_sup_left (Submodule.map_mono hk) _)) le_rfl
  have h := pencil (fun i : Fin 2 => (i.val:ℤ)) U D A L (by decide) Finset.univ
  have hbase : rk U L D + 2 * rk (cut U L D) (grow U L D) A ≤
      rk U L A + rk U L (A + D) := by
    simpa only [Fin.sum_univ_two,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
      Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,zero_smul,add_zero,one_smul,
      show (2:ℝ)-1 = 1 by norm_num,one_mul] using h
  rw [weight,weight,weight,weight,← mul_div_assoc,← add_div,← add_div]
  apply div_mono_p
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (by norm_num))).trans hbase

lemma profile_halve {K K' : Submodule ℤ X} {L L' : Submodule ℤ Y}
    {D : Pair X Y W} (hk : K' ≤ K) (hl : L' ≤ L) (J : Finset ℕ)
    (hx : ∀ t ∈ J, ∀ x ∈ depth p t K', ∀ y ∈ depth p t L, p^t • D x y = 0)
    (hy : ∀ t ∈ J, ∀ y ∈ depth p t L', ∀ x ∈ depth p t K, p^t • D x y = 0)
    (A : Pair X Y W) :
    profile p J K L D + 2 * profile p J K' L' A ≤
      profile p J K L A + profile p J K L (A + D) := by
  rw [profile,profile,profile,profile,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [smul_add]
  exact restricted_pencil (D:=p^t • D) (depth_mono hk t) (depth_mono hl t) (hx _ ht) (hy _ ht) _

end
end SlidingPencil
