import GroupCompression.Orbit
import GroupCompression.Envelope

/-! Optimizing over arbitrary subgroups, then passing to normal subgroups of the winner. -/
noncomputable section
namespace GroupCompression
open Subgroup
variable {G : Type*} [Group G]
def fragment (D U : Subgroup G) (i : MulAut G) := (pushSub D i).subgroupOf U

lemma fragment_map (D U : Subgroup G) (i : MulAut G) :
    (fragment D U i).map U.subtype = pushSub D i ⊓ U := subgroupOf_map_subtype _ _

lemma fragment_class (D U : Subgroup G) {n : ℕ} (h : (comb n).on D = ⊥) (i : MulAut G) :
    (comb n).on (fragment D U i) = ⊥ := by
  rw [← map_eq_bot_iff_of_injective _ U.subtype_injective,comb_map,fragment_map]
  apply eq_bot_iff.mpr
  apply (comb_mono n inf_le_left).trans
  unfold pushSub
  rw [← comb_map,h,Subgroup.map_bot]

variable [Finite G]
lemma fragment_cost (D U : Subgroup G) (i : MulAut G) :
    len (⁅fragment D U i,fragment D U i⁆ : Subgroup U) ≤ len (⁅D,D⁆ : Subgroup G) := by
  rw [← len_map _ U.subtype_injective,map_commutator,fragment_map]
  have h : ⁅pushSub D i,pushSub D i⁆ = pushSub ⁅D,D⁆ i := (map_commutator _ _ _).symm
  apply (len_le (commutator_mono inf_le_left inf_le_left)).trans
  rw [h,pushSub_len]

lemma fragment_strict {d : ℝ} (D U : Subgroup G) (h : Best (profit d D) U) (W : Subgroup U) (hw : W < ⊤) :
    (d-1) * (len U - len W) <
      d * avg (fun i => len (fragment D U i) - len (W ⊓ fragment D U i : Subgroup U)) := by
  have ht : (⊤ : Subgroup U).map U.subtype = U := by
    rw [← subgroupOf_self U,subgroupOf_map_subtype,inf_idem]
  have hm := map_subtype_lt_map_subtype.mpr hw
  rw [ht] at hm
  have hopt := h.strict hm
  have hu (i : MulAut G) : len (fragment D U i) = len (U ⊓ pushSub D i : Subgroup G) := by
    rw [← len_map _ U.subtype_injective,fragment_map,inf_comm]
  have hv (i : MulAut G) : len (W ⊓ fragment D U i : Subgroup U) =
      len (W.map U.subtype ⊓ pushSub D i : Subgroup G) := by
    rw [← len_map _ U.subtype_injective,Subgroup.map_inf _ _ _ U.subtype_injective,
      fragment_map,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans hm.le)]
  simp_rw [hu,hv,avg_sub]
  unfold profit at hopt
  rw [len_map _ U.subtype_injective] at hopt
  linarith

lemma fragment_width {d : ℝ} (hd : 0 ≤ d) (D U : Subgroup G) (h : Best (profit d D) U) :
    ∃ r : ℝ, d-1 < r * d ∧ Wide (logScale U) (nbot U) (ntop U)
      (fun i => enlarge (fragment D U i)) r := by
  let X := fun i => enlarge (fragment D U i)
  have hc (W : NG U) (hw : W < ntop U) :
      score (logScale U) X d W < score (logScale U) X d (ntop U) := by
    have hl (i : MulAut G) : len (fragment D U i) -
          len (W.val ⊓ fragment D U i : Subgroup U) ≤
          (logScale U).w (X i) - (logScale U).w (W ⊓ X i) := by
      let L := fragment D U i
      have hp : L ≤ (X i).val := le_sup_left
      have he := join_bound (inf_le_right : W.val ⊓ (X i).val ≤ (X i).val) hp
      rw [inf_assoc,inf_eq_right.mpr hp] at he
      change len L - len (W.val ⊓ L : Subgroup U) ≤ len (X i).val -
        len (W.val ⊓ (X i).val : Subgroup U)
      linarith
    have ht := (fragment_strict D U h W.val hw).trans_le
      (mul_le_mul_of_nonneg_left (avg_le hl) hd)
    have he (i : MulAut G) : ntop U ⊓ X i = X i := inf_eq_right.mpr (below _)
    unfold score
    simp_rw [he]
    rw [avg_sub] at ht
    rw [show (logScale U).w (ntop U) = len U from len_top]
    change d * _ - (d-1) * len W.val < _
    linarith
  obtain ⟨r,hr,he⟩ := Wide.rate (zero_le (ntop U)) (X := X) (d := d)
    (s := logScale U) (fun _ => zero_le _) (fun W _ => hc W)
  have hp (i : MulAut G) : ntop U ⊓ X i = X i := inf_eq_right.mpr (below _)
  simp_rw [hp] at he
  exact ⟨r,hr,he⟩

end GroupCompression
