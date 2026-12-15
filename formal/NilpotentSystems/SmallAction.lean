import NilpotentSystems.Distance

/-! An element moving less than twice the minimum commutes with the derived group. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {G Y : Type} [Group G] [Fintype Y] [Nonempty Y] [MulAction G Y]
  {a : G} {n c : ℕ}

lemma action_one [FaithfulSMul G Y] (h : ratio Y a = 1) : a = 1 := by
  let f (y : Y) := if a • y = y then (1:ℝ) else 0
  have e : (𝔼 y, (1 - f y)) = 0 := by
    rw [Finset.expect_sub_distrib,Fintype.expect_const]
    exact sub_eq_zero.mpr h.symm
  have hz := (Finset.expect_eq_zero_iff_of_nonneg
    (fun y _ => show 0 ≤ 1 - f y by unfold f;split <;> norm_num)).mp e
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=Y)
  intro y
  rw [one_smul]
  by_contra hy
  simpa [f,hy] using hz y (Finset.mem_univ _)

lemma comm_budget (Y : Type) [Fintype Y] [Nonempty Y] [MulAction G Y] (g a : G) :
    1 - ratio Y ⁅g,a⁆ ≤ 2 * (1 - ratio Y a) := by
  let f (y : Y) := if a • y = y then (1:ℝ) else 0
  have hr (y : Y) (h : a • y = y) (k : a • g⁻¹ • y = g⁻¹ • y) :
      ⁅g,a⁆ • y = y := by
    have ih : a⁻¹ • y = y := inv_smul_eq_iff.mpr h.symm
    rw [commutatorElement_def,mul_smul,ih,mul_smul,mul_smul,k,smul_inv_smul]
  have hl (y : Y) : f y + f (g⁻¹ • y) ≤ (if ⁅g,a⁆ • y = y then (1:ℝ) else 0) + 1 := by
    unfold f
    split <;> split <;> split <;> first | norm_num; done | grind
  have he : (𝔼 y, f (g⁻¹ • y)) = ratio Y a :=
    Fintype.expect_equiv (MulAction.toPerm g⁻¹) _ _ fun _ => rfl
  have hu := Finset.expect_le_expect (s:=Finset.univ) (fun y _ => hl y)
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,he,Fintype.expect_const] at hu
  change ratio Y a + ratio Y a ≤ ratio Y ⁅g,a⁆ + 1 at hu
  linarith

theorem small_central [Fintype G] [FaithfulSMul G Y] [MulAction.IsPretransitive G Y]
    (hc : lowerCentralSeries G (n+1+(c+2)) = ⊥)
    (ha : a ∈ layer G (n+1)) (hs : 1 - ratio Y a < (1/2:ℝ)^(c+1)) :
    a ∈ Subgroup.centralizer (lowerCentralSeries G 1 : Set G) := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro g hg
  apply commutatorElement_eq_one_iff_mul_comm.mp
  apply action_one (Y:=Y)
  by_contra hn
  have hx : ratio Y ⁅g,a⁆ ∈ fixed (n+2+1) (n+2+1+c) := by
    refine ⟨G,Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,⁅g,a⁆,by rwa [show n+2+1+c=n+1+(c+2) by omega],?_,rfl⟩
    rw [show n+2+1=2+(n+1) by omega]
    exact layer_bracket G 2 (n+1) (commutator_mem_commutator hg ha)
  have h := (motion_gap hx hn).trans (comm_budget Y g a)
  rw [pow_succ] at hs
  linarith

#print axioms small_central

end NilpotentSystems
