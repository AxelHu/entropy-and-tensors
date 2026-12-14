import GroupCompression.Pivot

/-! The two sides of the pivot cost the same, without a splitting. -/
noncomputable section
namespace GroupCompression
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G : Type*} [Group G] {B K : Subgroup G} [K.Normal] {x : G}

def out (s : shift B K x) : Subgroup G :=
  (stepHom s).range.comap (mk' K)

lemma out_contains (s : shift B K x) : K ≤ out s := by
  intro b hb
  rw [out,mem_comap,show mk' K b = 1 from (QuotientGroup.eq_one_iff _).mpr hb]
  exact (stepHom s).range.one_mem

lemma out_value (s : shift B K x) (b : G) (hb : b ∈ B) : ⁅x,b⁆ ∈ out s :=
  ⟨⟨b,hb⟩,stepHom_eq s _⟩

lemma cut_normal [B.Normal] (s : shift B K x) : (fix B K x).Normal where
  conj_mem b hb g := by
    obtain ⟨h,w⟩ := mem_fix.mp hb
    refine mem_fix.mpr ⟨Normal.conj_mem (inferInstance : B.Normal) b h g, ?_⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change mk' K _ = 1
    rw [step_conj s _ _ h]
    exact (QuotientGroup.eq_one_iff _).mpr (Normal.conj_mem (inferInstance : K.Normal) _ w g)

instance [B.Normal] (s : shift B K x) : (out s).Normal where
  conj_mem a ha g := by
    obtain ⟨b,hb⟩ := (show mk' K a ∈ (stepHom s).range from ha)
    refine ⟨⟨g*b.val*g⁻¹,Normal.conj_mem (inferInstance : B.Normal) _ b.property g⟩, ?_⟩
    rw [stepHom_eq] at hb
    rw [stepHom_eq]
    change mk' K ⁅x,g*b.val*g⁻¹⁆ = mk' K (g*a*g⁻¹)
    rw [step_conj s _ _ b.property]
    simp only [map_mul,map_inv,hb]

lemma cut_price [Finite G] (s : shift B K x) :
    len (out s) - len K = len B - len (fix B K x) := by
  have h := len_image (out_contains s)
  have e : (out s).map (mk' K) = (stepHom s).range :=
    map_comap_eq_self_of_surjective (mk'_surjective K) _
  rw [e] at h
  have d := len_split (stepHom s)
  rw [stepKer,len_within,inf_eq_left.mpr (fix_le _ _ _)] at d
  linarith

def cost (B K : Subgroup G) [K.Normal] (x : G) : ℝ :=
  len B - len (fix B K x)

lemma cost_nonneg [Finite G] (B K : Subgroup G) [K.Normal] (x : G) : 0 ≤ cost B K x :=
  sub_nonneg.mpr (len_le (fix_le _ _ _))

theorem two_ranks [Finite G] [B.Normal] (s : shift B K x) (y : G) :
    cost B K x + 2 * cost (fix B K x) (out s) y ≤ cost B K y + cost B K (y*x) := by
  let L := out s
  let T := fix B K x
  let V := fix B K y
  let W := fix B K (y*x)
  let D := fix B L y
  let E := fix T L y
  have hv : V ≤ D := fun _ h => mem_fix.mpr
    ⟨(mem_fix.mp h).1,out_contains s (mem_fix.mp h).2⟩
  have hw : W ≤ D := by
    intro b hb
    obtain ⟨h,r⟩ := mem_fix.mp hb
    refine mem_fix.mpr ⟨h,?_⟩
    have hu : Commute (mk' L (y*x)) (mk' L b) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (out_contains s r)
    have ht : Commute (mk' L x) (mk' L b) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (out_value s _ h)
    rw [map_mul] at hu
    have hy := hu.mul_left ht.inv_left
    rw [mul_inv_cancel_right, ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement] at hy
    exact (QuotientGroup.eq_one_iff _).mp hy
  have hE : E = T ⊓ D := by
    ext b
    rw [mem_inf,mem_fix,mem_fix (B := B) (K := L)]
    exact ⟨fun h => ⟨h.1,fix_le _ _ _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have hJ : V ⊓ W ≤ E := by
    intro b h
    refine hE.symm ▸ (show b ∈ T ⊓ D from ⟨?_,hv h.1⟩)
    obtain ⟨q,r⟩ := mem_fix.mp h.1
    have ht := (mem_fix.mp h.2).2
    refine mem_fix.mpr ⟨q,?_⟩
    have hy : Commute (mk' K y) (mk' K b) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr r
    have hu : Commute (mk' K (y*x)) (mk' K b) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr ht
    rw [map_mul] at hu
    have hx := hy.inv_left.mul_left hu
    rw [inv_mul_cancel_left, ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement] at hx
    exact (QuotientGroup.eq_one_iff _).mp hx
  have a := join_bound hv hw
  have d := join_bound (show T ≤ B from fix_le _ _ _) (show D ≤ B from fix_le _ _ _)
  rw [← hE] at d
  change len B - len T + 2 * (len T - len E) ≤ len B - len V + (len B - len W)
  linarith [len_le hJ]

end GroupCompression
