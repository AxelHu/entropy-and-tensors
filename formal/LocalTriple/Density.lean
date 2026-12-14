import LocalTriple.Fiber

/-! # Random-density threshold for a product of three subgroups -/
namespace LocalTriple
open Subgroup
variable {G : Type*} [Group G] [Finite G]

/-- A positive correlation condition in the local group A. -/
def Dense (A X Y P : Subgroup G) :=
  Nat.card X * Nat.card Y * Nat.card P ≤ Nat.card A * triangles X Y P

/-- A permuting pair of subgroups, phrased as factorization of its join. -/
def Factors (Y P : Subgroup G) :=
  ∀ g ∈ Y ⊔ P, ∃ y : Y, ∃ p : P, y.val * p.val⁻¹ = g

lemma product_bound {U X Y : Subgroup G} (hx : X ≤ U) (hy : Y ≤ U) :
    Nat.card X * Nat.card Y ≤ Nat.card U * Nat.card (X ⊓ Y : Subgroup G) := by
  let f : X × Y → Triangle U X Y := fun v =>
    ⟨v,U.mul_mem (hx v.1.property) (U.inv_mem (hy v.2.property))⟩
  have h : Function.Injective f := by intro _ _ e; exact congrArg Subtype.val e
  rw [←Nat.card_prod]
  exact (Nat.card_le_card_of_injective f h).trans (upper U X Y)

lemma product_lower (X Y P : Subgroup G) (h : Factors Y P) :
    Nat.card (X ⊓ (Y ⊔ P) : Subgroup G) * Nat.card (Y ⊓ P : Subgroup G) ≤
      triangles X Y P := by
  let U := X ⊓ (Y ⊔ P)
  let W := Y ⊓ P
  choose y p hp using (fun x : U => h x.val x.property.2)
  let f : U × W → Triangle X Y P := fun ⟨x,w⟩ =>
    ⟨(⟨(y x).val*w.val,Y.mul_mem (y x).property w.property.1⟩,
      ⟨(p x).val*w.val,P.mul_mem (p x).property w.property.2⟩),by
      change (y x).val*w.val*((p x).val*w.val)⁻¹ ∈ X
      rw [show (y x).val*w.val*((p x).val*w.val)⁻¹ = (y x).val*(p x).val⁻¹ by group,hp]
      exact x.property.1⟩
  let d : Triangle X Y P → G := fun v => v.val.1.val * v.val.2.val⁻¹
  have fd (x : U) (w : W) : d (f (x,w)) = x.val := by
    change (y x).val*w.val*((p x).val*w.val)⁻¹ = x.val
    rw [←hp x]
    group
  have inj : Function.Injective f := by
    rintro ⟨x,w⟩ ⟨x',w'⟩ e
    have ex := congrArg d e
    rw [fd,fd] at ex
    have ex' : x = x' := Subtype.ext ex
    subst x'
    have ew : (y x).val*w.val = (y x).val*w'.val :=
      congrArg (fun v => v.val.1.val) e
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel ew))
  simpa only [U,W,Nat.card_prod,triangles] using Nat.card_le_card_of_injective f inj

theorem dense_of_last {A X Y P : Subgroup G}
    (hx : X ≤ A) (hy : Y ≤ A) (hp : P ≤ A) (h : Factors Y P) : Dense A X Y P := by
  let S := Y ⊔ P
  have h₁ := product_bound (U := S) (X := Y) (Y := P) le_sup_left le_sup_right
  have h₂ := product_bound hx (show S ≤ A from sup_le hy hp)
  unfold Dense
  calc
    _ = Nat.card X * (Nat.card Y * Nat.card P) := by ring
    _ ≤ Nat.card X * (Nat.card S * Nat.card (Y ⊓ P : Subgroup G)) := Nat.mul_le_mul_left _ h₁
    _ = Nat.card X * Nat.card S * Nat.card (Y ⊓ P : Subgroup G) := by ring
    _ ≤ Nat.card A * Nat.card (X ⊓ S : Subgroup G) * Nat.card (Y ⊓ P : Subgroup G) :=
      Nat.mul_le_mul_right _ h₂
    _ ≤ Nat.card A * triangles X Y P := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (product_lower X Y P h)

theorem dense_of_pair {A X Y P : Subgroup G}
    (hx : X ≤ A) (hy : Y ≤ A) (hp : P ≤ A)
    (h : Factors Y P ∨ Factors X Y ∨ Factors X P) : Dense A X Y P := by
  rcases h with h|h|h
  · exact dense_of_last hx hy hp h
  · unfold Dense
    rw [rotate,rotate,mul_comm _ (Nat.card P),←mul_assoc]
    exact dense_of_last hp hx hy h
  · unfold Dense
    rw [rotate,flip Y,mul_comm (Nat.card X)]
    exact dense_of_last hy hx hp h

end LocalTriple
