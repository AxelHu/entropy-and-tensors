import GroupCompression.Visible

/-! Characteristic compression of a possibly non-normal class-two subgroup. -/
noncomputable section
namespace GroupCompression
open Subgroup
variable {G : Type*} [Group G] [Finite G]

lemma orbit_price {d : ℝ} (hd : 0 ≤ d) (D U : Subgroup G) (h : Best (profit d D) U) :
    len G - len U ≤ d * (len G - len D) := by
  have he := h.1 ⊤
  have ht := avg_le (fun i : MulAut G =>
    len_le (show U ⊓ pushSub D i ≤ U from inf_le_left))
  rw [avg_const] at ht
  unfold profit at he
  simp only [top_inf_eq,pushSub_len,avg_const,len_top] at he
  linarith only [he,mul_le_mul_of_nonneg_left ht hd]

theorem force_comb [Group.IsNilpotent G] (D U : Subgroup G) {n : ℕ}
    (h : (comb n).on D = ⊥) (ho : Best (profit ((n+1:ℕ):ℝ) D) U) :
    (comb n).on U = ⊥ := by
  obtain ⟨r,hr,hw⟩ := fragment_width (Nat.cast_nonneg _) D U ho
  have hv := law_comb hr hw (fragment_class D U h)
  have ht : (⊤ : Subgroup U).map U.subtype = U := by
    rw [← subgroupOf_self U,subgroupOf_map_subtype,inf_idem]
  have he : (comb n).on (⊤ : Subgroup U) = ⊥ := (comb_top _).trans hv
  rw [← map_eq_bot_iff_of_injective _ U.subtype_injective,comb_map,ht] at he
  exact he

theorem nilpotent_symmetrize [Group.IsNilpotent G] (D : Subgroup G) {n : ℕ}
    (h : (comb n).on D = ⊥) :
    ∃ U : Subgroup G, U.Characteristic ∧ (comb n).on U = ⊥ ∧ U.index ≤ D.index ^ (n+1) := by
  obtain ⟨U,hu,ho⟩ := orbit_best (Nat.cast_nonneg (α := ℝ) (n+1)) D
  exact ⟨U,hu,force_comb D U h ho,index_bound _ _ _ (orbit_price (Nat.cast_nonneg _) D U ho)⟩

lemma derived_price {I : Type*} [Finite I] [Nonempty I] {L : I → Subgroup G}
    {r b : ℝ} (hr : 2 < r * 3)
    (hw : Wide (logScale G) (nbot G) (ntop G) (fun i => enlarge (L i)) r)
    (h : lowerCentralSeries G 2 = ⊥)
    (hb : ∀ i, len (⁅L i,L i⁆ : Subgroup G) ≤ b) : len (commutator G) ≤ 3*b := by
  have hh := pair_wide (logScale G) (pairing G) rfl (bracket_left _) (bracket_right _)
    (bracket_left _) hw hw
  have hm := hh.2 (nbot G) le_rfl (zero_le _)
  have ht (i : I) : (logScale G).w (bracket (enlarge (L i)) (enlarge (L i))) -
      (logScale G).w (nbot G ⊓ bracket (enlarge (L i)) (enlarge (L i))) ≤ b := by
    have hl := cost_enlarge (L i)
    rw [h,sup_bot_eq] at hl
    rw [inf_eq_left.mpr (zero_le _),show (logScale G).w (nbot G) = 0 from len_bot,sub_zero]
    exact (len_le hl).trans (hb i)
  have he := hm.trans (avg_le ht)
  rw [avg_const,show (logScale G).w (nbot G) = 0 from len_bot,sub_zero] at he
  change (r + r - 1) * len (commutator G) ≤ b at he
  nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (length_pos (commutator G))]

theorem class_two_symmetry [Group.IsNilpotent G] (D : Subgroup G) (h : ⁅⁅D,D⁆,D⁆ = ⊥) :
    ∃ U : Subgroup G, U.Characteristic ∧ ⁅⁅U,U⁆,U⁆ = ⊥ ∧
       (len G - len U ≤ 3 * (len G - len D)) ∧
       len (⁅U,U⁆ : Subgroup G) ≤ 3 * len (⁅D,D⁆ : Subgroup G) := by
  obtain ⟨U,hu,ho⟩ := orbit_best (show (0:ℝ) ≤ 3 by norm_num) D
  obtain ⟨r,hr,hw⟩ := fragment_width (by norm_num) D U ho
  have hv := law_comb (n := 2) (by norm_num; linarith) hw
    (fragment_class D U (n := 2) h)
  refine ⟨U,hu,?_,orbit_price (by norm_num) D U ho,?_⟩
  · have ht : (⊤ : Subgroup U).map U.subtype = U := by
      rw [← subgroupOf_self U,subgroupOf_map_subtype,inf_idem]
    have he : ⁅⁅(⊤ : Subgroup U),⊤⁆,⊤⁆ = ⊥ := hv
    rw [← map_eq_bot_iff_of_injective _ U.subtype_injective,map_commutator,map_commutator,ht] at he
    exact he
  · rw [← map_subtype_commutator,len_map _ U.subtype_injective]
    exact derived_price (by linarith) hw hv (fragment_cost D U)

theorem characteristic_neumann (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ U : Subgroup G, U.Characteristic ∧ ⁅⁅U,U⁆,U⁆ = ⊥ ∧
      (U.index : ℝ) * (Nat.card (commutator U) : ℝ) ≤ ((commProb G : ℝ)⁻¹)^15 := by
  obtain ⟨D,hd,hp⟩ := class_two_log G
  obtain ⟨U,hu,he,h₁,h₂⟩ := class_two_symmetry D hd
  have h : 0 < (commProb G : ℝ) := by rw [cpReal]; exact div_pos (pos _) (pow_pos (pos _) _)
  exact ⟨U,hu,he,exp_price U h (by norm_num; linarith)⟩

end GroupCompression
