import BiasCompression.Pencil

/-! Simultaneous compression of an entire linear family of module
homomorphisms. Its cost is controlled by the mean, not maximum, rank. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable {X : Type*} [AddCommGroup X] [Module R X]
  {q : ℕ} (s : Fin q → R) (B : X →ₗ[R] M →ₗ[R] N)
  [Finite M] [Finite N]

lemma gain [Fintype X] (sep : ∀ i j, i ≠ j → IsUnit (s i - s j))
    (U : Submodule R M) (L : Submodule R N) (a : X) :
    (Fintype.card X : ℝ) * ((q:ℝ)-1) * rk U L (B a) +
      q * ∑ x, rk (cut U L (B a)) (grow U L (B a)) (B x) ≤
      q * ∑ x, rk U L (B x) := by
  have h := sum_le_sum (s := univ) (fun (x : X) _ =>
    pencil s U (B a) (B x) L sep univ)
  have e (i : Fin q) : ∑ x, rk U L (B x + s i • B a) = ∑ x, rk U L (B x) := by
    simpa using Equiv.sum_comp (Equiv.addRight (s i • a)) (fun x => rk U L (B x))
  simp only [card_univ,Fintype.card_fin,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum] at h
  rw [sum_comm] at h
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith

omit [Finite N] in
lemma strict (U : Submodule R M) (L : Submodule R N) (D : M →ₗ[R] N)
    (y : M) (hy : y ∈ U) (hDy : D y ∉ L) :
    Nat.card (cut U L D) < Nat.card U := by
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite (cut U L D)
  have sub : cut U L D ≤ U := inf_le_left
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective _ (Submodule.inclusion_injective sub)
  intro surj
  obtain ⟨z,hz⟩ := surj ⟨y,hy⟩
  have e : z.val = y := congrArg Subtype.val hz
  apply hDy; rw [← e]; exact z.property.2

theorem remove [Fintype X] (sep : ∀ i j, i ≠ j → IsUnit (s i - s j))
    (U : Submodule R M) (L : Submodule R N) :
    ∃ (V : Submodule R M) (H : Submodule R N),
      (∀ x y, y ∈ V → B x y ∈ H) ∧
      (Fintype.card X : ℝ) * ((q:ℝ)-1) * (vol U - vol V + vol H - vol L) ≤
        2 * q * ∑ x, rk U L (B x) := by
  by_cases h : ∀ x y, y ∈ U → B x y ∈ L
  · refine ⟨U,L,h,?_⟩
    simp only [sub_self,zero_add,mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => rk_nonneg ..))
  push Not at h
  obtain ⟨a,y,hy,hB⟩ := h
  have hlt := strict U L (B a) y hy hB
  obtain ⟨V,H,wh,hv⟩ := remove sep (cut U L (B a)) (grow U L (B a))
  refine ⟨V,H,wh,?_⟩
  have e : vol U - vol V + vol H - vol L =
      (vol (cut U L (B a)) - vol V + vol H - vol (grow U L (B a))) +
        2 * rk U L (B a) := by
    have i : rk U L (B a) = vol (grow U L (B a)) - vol L := rfl
    have j : rk U L (B a) = vol U - vol (cut U L (B a)) := rk_ker U L (B a)
    linarith
  rw [e]; linarith [gain s B sep U L a]
termination_by Nat.card U

theorem compress [Fintype X] (sep : ∀ i j, i ≠ j → IsUnit (s i - s j)) :
    ∃ (V : Submodule R M) (H : Submodule R N),
      (∀ x y, y ∈ V → B x y ∈ H) ∧
      (Fintype.card X : ℝ) * ((q:ℝ)-1) * (vol M - vol V + vol H) ≤
        2 * q * ∑ x, vol (B x).range := by
  simpa only [vol_top,vol_bot,rk,sub_zero,bot_sup_eq,← LinearMap.range_eq_map] using remove s B sep ⊤ ⊥

end
end BiasCompression
