import ClassThree.Count
import Mathlib.Tactic.Group

/-! # Local triangle counts -/
namespace LocalTriple
open Subgroup
variable {G : Type*} [Group G]

/-- An element is a triangle of subgroup elements with product one;
the omitted vertex is determined. -/
abbrev Triangle (X Y P : Subgroup G) :=
  {v : Y × P // v.1.val * v.2.val⁻¹ ∈ X}

noncomputable def triangles (X Y P : Subgroup G) := Nat.card (Triangle X Y P)

lemma flip (X Y P : Subgroup G) : triangles X Y P = triangles X P Y := by
  apply Nat.card_congr
  let swap (U V : Subgroup G) (v : Triangle X U V) : Triangle X V U :=
    ⟨v.val.swap, by simpa using X.inv_mem v.property⟩
  exact ⟨swap Y P,swap P Y,fun _ => rfl,fun _ => rfl⟩

lemma rotate (X Y P : Subgroup G) : triangles X Y P = triangles Y P X := by
  apply Nat.card_congr
  let f : Triangle X Y P → Triangle Y P X := fun ⟨⟨y,p⟩,h⟩ =>
    ⟨(p⁻¹,⟨y.val*p.val⁻¹,h⟩),by
      change p.val⁻¹ * (y.val*p.val⁻¹)⁻¹ ∈ Y
      simp⟩
  let g : Triangle Y P X → Triangle X Y P := fun ⟨⟨p,x⟩,h⟩ =>
    ⟨(⟨(p.val*x.val⁻¹)⁻¹,Y.inv_mem h⟩,p⁻¹),by
      change (p.val*x.val⁻¹)⁻¹ * (p.val⁻¹)⁻¹ ∈ X
      simp [mul_assoc]⟩
  refine ⟨f,g,?_,?_⟩
  · rintro ⟨⟨y,p⟩,h⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> simp [f,g]
  · rintro ⟨⟨p,x⟩,h⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> simp [f,g,mul_assoc]

/-- All pairs whose difference lies in a subgroup have bounded multiplicity. -/
lemma upper [Finite G] (X Y P : Subgroup G) :
    triangles X Y P ≤ Nat.card X * Nat.card (Y ⊓ P : Subgroup G) := by
  let f : Triangle X Y P → X := fun v => ⟨_,v.property⟩
  let e : Triangle X Y P := ⟨(1,1),by simp⟩
  letI : Nonempty (Triangle X Y P) := ⟨e⟩
  let g := Function.invFun f
  have hg (v : Triangle X Y P) : f (g (f v)) = f v :=
    Function.invFun_eq ⟨v,rfl⟩
  let a (v : Triangle X Y P) := v.val.1.val
  let b (v : Triangle X Y P) := v.val.2.val
  have shift (v : Triangle X Y P) : (a (g (f v)))⁻¹ * a v = (b (g (f v)))⁻¹ * b v := by
    have h : a (g (f v)) * (b (g (f v)))⁻¹ = a v * (b v)⁻¹ := congrArg Subtype.val (hg v)
    exact (inv_mul_eq_iff_eq_mul.mpr (by rw [←mul_assoc,h];group))
  let j : Triangle X Y P → X × ↥(Y ⊓ P : Subgroup G) := fun v =>
    (f v,⟨(a (g (f v)))⁻¹ * a v,Y.mul_mem (Y.inv_mem (g (f v)).val.1.property)
      v.val.1.property,show _ ∈ P by
        rw [shift]
        exact P.mul_mem (P.inv_mem (g (f v)).val.2.property) v.val.2.property⟩)
  have inj : Function.Injective j := by
    intro v w h
    have h₁ : f v = f w := congrArg Prod.fst h
    have h₂ : (a (g (f v)))⁻¹ * a v = (a (g (f w)))⁻¹ * a w :=
      congrArg (fun u => u.2.val) h
    have hv : a v = a w := mul_left_cancel (h₁ ▸ h₂)
    have hw : b v = b w := by
      rw [shift,shift,h₁] at h₂
      exact mul_left_cancel h₂
    exact Subtype.ext (Prod.ext (Subtype.ext hv) (Subtype.ext hw))
  simpa only [Nat.card_prod,triangles] using Nat.card_le_card_of_injective j inj

end LocalTriple
