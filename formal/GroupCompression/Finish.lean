import GroupCompression.Select
import GroupCompression.Rotate

/-! The polynomial Neumann bound on nilpotent groups. -/
noncomputable section
namespace GroupCompression
open Subgroup
open scoped commutatorElement
universe u

theorem centralize (n : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G]
    (bound : Nat.card G ≤ n) :
    ∃ H : Subgroup G, ⁅⁅H,H⁆,H⁆ = ⊥ ∧
      len G - len H + len (⁅H,H⁆ : Subgroup G) ≤ len (commutator G) := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases h : lowerCentralSeries G 2 = ⊥
    · exact ⟨⊤,h,by rw [len_top,sub_self,zero_add]; exact le_rfl⟩
    obtain ⟨K,hK,hp⟩ := pay_once h
    obtain ⟨C,hC,hq⟩ := ih (Nat.card K) (hK.trans_le bound) K le_rfl
    refine ⟨C.map K.subtype,?_,?_⟩
    · rw [← map_commutator,← map_commutator,hC,Subgroup.map_bot]
    · rw [← map_commutator,len_map _ K.subtype_injective,len_map _ K.subtype_injective]
      linarith

theorem class_two_log (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ H : Subgroup G, ⁅⁅H,H⁆,H⁆ = ⊥ ∧
      len G - len H + len (⁅H,H⁆ : Subgroup G) ≤ -5 * Real.log (commProb G : ℝ) := by
  obtain ⟨K,hK⟩ := first_bound G
  obtain ⟨C,hC,hq⟩ := centralize (Nat.card K) K le_rfl
  refine ⟨C.map K.subtype,?_,?_⟩
  · rw [← map_commutator,← map_commutator,hC,Subgroup.map_bot]
  · rw [← map_commutator,len_map _ K.subtype_injective,len_map _ K.subtype_injective]
    linarith

lemma exp_price {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {e : ℝ} (he : 0 < e) {c : ℕ}
    (h : len G - len H + len (⁅H,H⁆ : Subgroup G) ≤ -(c:ℝ) * Real.log e) :
    (H.index : ℝ) * (Nat.card (commutator H) : ℝ) ≤ (e⁻¹)^c := by
  have hi : 0 < (H.index : ℝ) :=
    by exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H))
  have hp : 0 < (Nat.card (commutator H) : ℝ) := pos _
  have hd := len_rel (le_top : H ≤ ⊤)
  rw [relIndex_top_right,len_top] at hd
  rw [← Real.log_le_log_iff (mul_pos hi hp) (pow_pos (inv_pos.mpr he) c),
      Real.log_mul hi.ne' hp.ne', hd, Real.log_pow,Real.log_inv]
  rw [← map_subtype_commutator,len_map _ H.subtype_injective,neg_mul,← mul_neg] at h
  exact h

theorem polynomial_neumann (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ H : Subgroup G, ⁅⁅H,H⁆,H⁆ = ⊥ ∧
      (H.index : ℝ) * (Nat.card (commutator H) : ℝ) ≤ ((commProb G : ℝ)⁻¹)^5 := by
  obtain ⟨H,c,h⟩ := class_two_log G
  have hp : 0 < (commProb G : ℝ) := by rw [cpReal]; exact div_pos (pos _) (pow_pos (pos _) _)
  exact ⟨H,c,exp_price H hp (by norm_num; simpa only [neg_mul] using h)⟩

end GroupCompression
