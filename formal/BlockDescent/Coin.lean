import BlockDescent.Layer

/-! One finite cyclic target detects all target groups. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


def point (m : ℕ) : AddCircle (1 : ℚ) := ↑((1 : ℚ) / m)

abbrev Coin (m : ℕ) := AddSubgroup.zmultiples (point m)

lemma point_mem {m : ℕ} (hm : 0 < m) {x : AddCircle (1 : ℚ)} (hx : m • x = 0) :
    x ∈ Coin m := by
  haveI : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  obtain ⟨n,_,rfl⟩ := (AddCircle.nsmul_eq_zero_iff hm).mp hx
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n,?_⟩
  rw [point,←AddCircle.coe_zsmul]
  simp [zsmul_eq_mul,div_eq_mul_inv]

lemma coin_finite {m : ℕ} (hm : 0 < m) : Finite (Coin m) := by
  have h : IsOfFinAddOrder (point m) := by
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨m,hm,?_⟩
    rw [point,←AddCircle.coe_nsmul, nsmul_eq_mul]
    have he : (m:ℚ) * (1 / m : ℚ) = 1 := by
      field_simp
    rw [he,AddCircle.coe_period]
  exact h.finite_zmultiples

variable {W : Type*} [AddCommGroup W]
    {U : Submodule ℤ X} {V : Submodule ℤ Y}

def count (U : Submodule ℤ X) (V : Submodule ℤ Y) : ℕ :=
  Nat.card (X ⧸ U) * Nat.card (Y ⧸ V)

lemma into [Finite (X ⧸ U)] (x : X) : Nat.card (X ⧸ U) • x ∈ U := by
  letI := Fintype.ofFinite (X ⧸ U)
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change U.mkQ (_ • x) = 0
  rw [map_nsmul,Nat.card_eq_fintype_card,card_nsmul_eq_zero]

lemma annihilate [Finite (X ⧸ U)] [Finite (Y ⧸ V)]
    (f : family U V W) (x : X) (y : Y) : count U V • f.val x y = 0 := by
  have h := f.property _ (into x) _ (into y)
  rw [map_nsmul,map_nsmul,LinearMap.smul_apply] at h
  rw [count,mul_comm,mul_smul]
  exact h

lemma separate [Finite (X ⧸ U)] [Finite (Y ⧸ V)]
    (a : ℤ) (x : X) (y : Y)
    (h : ∀ g : family U V (Coin (count U V)), a • g.val x y = 0)
    (f : family U V W) : a • f.val x y = 0 := by
  apply CharacterModule.eq_zero_of_character_apply
  intro χ
  have hm : 0 < count U V := Nat.mul_pos Nat.card_pos Nat.card_pos
  let g : Form X Y (Coin (count U V)) := {
    toFun := fun z => {
      toFun := fun w => ⟨χ (f.val z w),point_mem hm (by
        rw [←map_nsmul,annihilate,map_zero])⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hg : g ∈ family U V (Coin (count U V)) := by
    intro z hz w hw
    apply Subtype.ext
    change χ (f.val z w) = 0
    rw [f.property z hz w hw,map_zero]
  rw [map_zsmul]
  exact congrArg Subtype.val (h ⟨g,hg⟩)

end
end BlockDescent
