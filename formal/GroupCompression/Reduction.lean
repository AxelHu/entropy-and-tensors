import GroupCompression.Monotone

/-! The precise external input for passing from nilpotent to arbitrary groups. -/
noncomputable section
namespace GroupCompression
open Subgroup
variable {G : Type*} [Group G]

lemma char_through {F : Subgroup G} (hf : F.Characteristic) {U : Subgroup F}
    (hu : U.Characteristic) : (U.map F.subtype).Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro g
  let g' : MulAut F :=
    { toFun := fun x => ⟨g x,characteristic_iff_le_comap.mp hf g x.property⟩
      invFun := fun x => ⟨g.symm x,characteristic_iff_le_comap.mp hf g.symm x.property⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (g.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (g.map_mul _ _) }
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨g' x,characteristic_iff_le_comap.mp hu g' hx,rfl⟩

variable [Finite G]
theorem neumann_reduction (F : Subgroup G) [Group.IsNilpotent F] (hf : F.Characteristic)
    (hGR : (F.index : ℝ) ≤ (commProb F : ℝ) * ((commProb G : ℝ)⁻¹)^2) :
    (∃ H : Subgroup G, ⁅⁅H,H⁆,H⁆ = ⊥ ∧
      (H.index : ℝ) * (Nat.card (commutator H) : ℝ) ≤ ((commProb G : ℝ)⁻¹)^6) ∧
    (∃ U : Subgroup G, U.Characteristic ∧ ⁅⁅U,U⁆,U⁆ = ⊥ ∧
      (U.index : ℝ) * (Nat.card (commutator U) : ℝ) ≤ ((commProb G : ℝ)⁻¹)^16) := by
  have hp : 0 < (commProb G : ℝ) := by rw [cpReal]; exact div_pos (pos _) (pow_pos (pos _) _)
  have promote (H : Subgroup F) (n : ℕ) (h : (H.index : ℝ) * (Nat.card (commutator H) : ℝ) ≤
      ((commProb F : ℝ)⁻¹)^(n+1)) : ((H.map F.subtype).index : ℝ) *
      (Nat.card (commutator (H.map F.subtype)) : ℝ) ≤ ((commProb G : ℝ)⁻¹)^(n+2) := by
    have hc : Nat.card (commutator (H.map F.subtype)) = Nat.card (commutator H) := by
      rw [← card_map_of_injective (K := commutator (H.map F.subtype))
          (H.map F.subtype).subtype_injective,
        ← card_map_of_injective (K := commutator H) H.subtype_injective,
        map_subtype_commutator,map_subtype_commutator,← map_commutator,
        card_map_of_injective F.subtype_injective]
    rw [hc,index_map_subtype,Nat.cast_mul,mul_right_comm,pow_add]
    have ha := inv_anti₀ hp (cp_mono F)
    have hb : 0 < (commProb F : ℝ) := hp.trans_le (cp_mono F)
    have he := mul_le_mul h hGR (Nat.cast_nonneg _) (pow_nonneg (inv_pos.mpr hb).le _)
    rw [pow_succ,← mul_assoc,mul_assoc _ (commProb F : ℝ)⁻¹ (commProb F : ℝ),
      inv_mul_cancel₀ hb.ne',mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr hb).le ha _)
      (pow_nonneg (inv_pos.mpr hp).le _))
  obtain ⟨H,he,ha⟩ := polynomial_neumann F
  obtain ⟨U,hu,hc,hb⟩ := characteristic_neumann F
  refine ⟨⟨H.map F.subtype,?_,promote H 4 ha⟩,⟨U.map F.subtype,char_through hf hu,?_,promote U 14 hb⟩⟩
  · rw [← map_commutator,← map_commutator,he,Subgroup.map_bot]
  · rw [← map_commutator,← map_commutator,hc,Subgroup.map_bot]

end GroupCompression
