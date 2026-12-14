import LayerPacking.PairRank
import LayerPacking.Paths

/-! One pivot for a finite set of layers. The profile is chosen before summing
the two translates, so there is no independence assumption across layers. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


variable [Finite X] [Finite Y] [Finite W]

lemma weight_pencil
    {U U' : Submodule ℤ X} {V V' : Submodule ℤ Y} {D : Pair X Y W}
    (hx : U' ≤ U) (hy : V' ≤ V) (h₁ : U' ≤ D.ker) (h₂ : V' ≤ D.flip.ker)
    (A : Pair X Y W) :
    weight p U V D + 2 * weight p U' V' A ≤ weight p U V A + weight p U V (A+D) := by
  haveI := hom_finite Y W
  let L := vanish W V
  have hl : grow U L D ≤ vanish W V' := by
    apply sup_le
    · exact fun f hf y h => hf y (hy h)
    · rintro _ ⟨x,_,rfl⟩ y h
      exact LinearMap.congr_fun (show D.flip y = 0 from h₂ h) x
  have hk : U' ≤ cut U L D := by
    apply le_inf hx
    intro x h
    change D x ∈ L
    rw [show D x = 0 from h₁ h];exact L.zero_mem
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

def profile (p : ℕ) (J : Finset ℕ) (K : Submodule ℤ X) (L : Submodule ℤ Y)
    (D : Pair X Y W) : ℝ :=
  ∑ t ∈ J, weight p (depth p t K) (depth p t L) (p^t • D)

lemma profile_step (hp : p.Prime) (J : Finset ℕ) {m : ℕ} (hm : ∀ t ∈ J, 2*m ≤ t)
    (K : Submodule ℤ X) (L : Submodule ℤ Y) (D : Pair X Y W)
    {b : ℝ} (hD : cod p (depth p m D.ker) ≤ b)
    (hD' : cod p (depth p m D.flip.ker) ≤ b) :
    ∃ (K' : Submodule ℤ X) (L' : Submodule ℤ Y),
      cod p K' + cod p L' ≤ cod p K + cod p L + 4*b ∧
      ∀ A : Pair X Y W, profile p J K L D + 2 * profile p J K' L' A ≤
        profile p J K L A + profile p J K L (A + D) := by
  obtain ⟨M,hM,hi⟩ := high_available hp D.ker m
  obtain ⟨N,hN,hj⟩ := high_available hp D.flip.ker m
  refine ⟨K ⊓ M,L ⊓ N,?_,?_⟩
  · linarith [cod_inf (p:=p) K M,cod_inf (p:=p) L N]
  intro A
  rw [profile,profile,profile,profile,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [smul_add]
  have h₁ : depth p t (K ⊓ M) ≤ LinearMap.ker (p^t • D) := by
    rw [ker_smul];exact (depth_mono inf_le_right t).trans (hi _ (hm t ht))
  have h₂ : depth p t (L ⊓ N) ≤ (p^t • D).flip.ker := by
    rw [show (p^t • D).flip = p^t • D.flip by ext; rfl,ker_smul]
    exact (depth_mono inf_le_right t).trans (hj _ (hm t ht))
  exact weight_pencil (depth_mono inf_le_left t) (depth_mono inf_le_left t) h₁ h₂ _

end
end LayerPacking
