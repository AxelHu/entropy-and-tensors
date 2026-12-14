import LocalTriple.Fiber

/-! # Lifting local triangles to the opposite triple -/
namespace LocalTriple
open Subgroup
variable {G : Type*} [Group G] [Finite G]

lemma scale {E V : Type*} [Finite E] [Finite V] [Nonempty E]
    {U W : Subgroup G} (f : E → V) (a b : E → G)
    (fib : ∀ u v, f u = f v → (a u)⁻¹ * a v ∈ U ∧ (b u)⁻¹ * b v ∈ W)
    (uniq : ∀ u v, f u = f v → a u = a v → b u = b v → u = v) :
    Nat.card E ≤ Nat.card V * Nat.card U * Nat.card W := by
  let g := Function.invFun f
  have hg (v : E) : f (g (f v)) = f v := Function.invFun_eq ⟨v,rfl⟩
  let j : E → (V × U) × W := fun v =>
    ((f v,⟨_,(fib _ _ (hg v)).1⟩),⟨_,(fib _ _ (hg v)).2⟩)
  have inj : Function.Injective j := by
    intro x y h
    have hf : f x = f y := congrArg (fun v => v.1.1) h
    have ha : (a (g (f x)))⁻¹ * a x = (a (g (f y)))⁻¹ * a y :=
      congrArg (fun v => v.1.2.val) h
    have hb : (b (g (f x)))⁻¹ * b x = (b (g (f y)))⁻¹ * b y :=
      congrArg (fun v => v.2.val) h
    rw [hf] at ha hb
    exact uniq x y hf (mul_left_cancel ha) (mul_left_cancel hb)
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective j inj

omit [Finite G] in
lemma pair_shift {A B C : Subgroup G} {z w y p : G}
    (hz : z ∈ B ⊓ C) (hw : w ∈ B ⊓ C) (hy : y ∈ A) (hp : p ∈ A)
    (e : z*y = w*p) : z⁻¹*w ∈ A ⊓ B ⊓ C := by
  have ha : z⁻¹*w = y*p⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ←mul_assoc,e]; group
  exact ⟨⟨ha.symm ▸ A.mul_mem hy (A.inv_mem hp),B.mul_mem (B.inv_mem hz.1) hw.1⟩,
    C.mul_mem (C.inv_mem hz.2) hw.2⟩

theorem lift (A B C D : Subgroup G) :
    triangles (A ⊓ B) (A ⊓ C) (A ⊓ D) *
        Nat.card (B ⊓ C : Subgroup G) * Nat.card (B ⊓ D : Subgroup G) ≤
      triangles B C D * Nat.card (A ⊓ B ⊓ C : Subgroup G) *
        Nat.card (A ⊓ B ⊓ D : Subgroup G) := by
  let T := Triangle (A ⊓ B) (A ⊓ C) (A ⊓ D)
  let Z := B ⊓ C
  let Q := B ⊓ D
  let E := (T × Z) × Q
  letI : Nonempty E := ⟨((⟨(1,1),by simp⟩,1),1)⟩
  let f : E → Triangle B C D := fun ⟨⟨⟨⟨y,p⟩,h⟩,z⟩,q⟩ =>
    ⟨(⟨z.val*y.val,C.mul_mem z.property.2 y.property.2⟩,
      ⟨q.val*p.val,D.mul_mem q.property.2 p.property.2⟩),by
      change z.val*y.val*(q.val*p.val)⁻¹ ∈ B
      rw [show z.val*y.val*(q.val*p.val)⁻¹ = z.val*(y.val*p.val⁻¹)*q.val⁻¹ by group]
      exact B.mul_mem (B.mul_mem z.property.1 h.2) (B.inv_mem q.property.1)⟩
  let a (v : E) := v.1.2.val
  let b (v : E) := v.2.val
  have fib (u v : E) (e : f u = f v) :
      (a u)⁻¹ * a v ∈ A ⊓ B ⊓ C ∧ (b u)⁻¹ * b v ∈ A ⊓ B ⊓ D := by
    exact ⟨pair_shift u.1.2.property v.1.2.property u.1.1.val.1.property.1
        v.1.1.val.1.property.1 (congrArg (fun t => t.val.1.val) e),
      pair_shift u.2.property v.2.property u.1.1.val.2.property.1
        v.1.1.val.2.property.1 (congrArg (fun t => t.val.2.val) e)⟩
  have uniq (u v : E) (e : f u = f v) (ha : a u = a v) (hb : b u = b v) : u = v := by
    have hc : a u * u.1.1.val.1.val = a v * v.1.1.val.1.val :=
      congrArg (fun t => t.val.1.val) e
    have hd : b u * u.1.1.val.2.val = b v * v.1.1.val.2.val :=
      congrArg (fun t => t.val.2.val) e
    rw [ha] at hc
    rw [hb] at hd
    exact Prod.ext (Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (mul_left_cancel hc))
      (Subtype.ext (mul_left_cancel hd)))) (Subtype.ext ha)) (Subtype.ext hb)
  simpa only [E,Nat.card_prod,triangles] using scale f a b fib uniq

end LocalTriple
