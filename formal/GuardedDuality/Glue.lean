import GuardedDuality.Shannon

/-!
# The finite conditional product

Glue two copies of a finite law along any observation F. This file
calculates both marginals and all rectangular cells that refine F.
-/
namespace GuardedDuality.Law
open scoped Classical
noncomputable section

variable {Ω α B : Type*} [Fintype Ω] (u : Law Ω) (f : α → Ω → B) (F : Set α)

abbrev Pair (f : α → Ω → B) (F : Set α) := {z : Ω × Ω // matchOn f F z.1 z.2}

def weight (z : Pair f F) : ℝ := u.p z.val.1 * u.p z.val.2 / u.mass f F z.val.1

lemma double (g : Ω → Ω → ℝ) :
    (∑ z : Pair f F, u.weight f F z * g z.val.1 z.val.2) =
    ∑ x, ∑ y, if matchOn f F x y then u.p x * u.p y / u.mass f F x * g x y else 0 := by
  let t : Ω × Ω → Prop := fun z => matchOn f F z.1 z.2
  let a : Ω × Ω → ℝ := fun z => u.p z.1 * u.p z.2 / u.mass f F z.1 * g z.1 z.2
  have eq := Finset.sum_subtype (p := t) (F := inferInstance) (Finset.univ.filter t) (by simp) a
  change (∑ z : {z // t z}, a z.val) = _
  rw [← eq,Finset.sum_filter,Fintype.sum_prod_type]

lemma fst (g : Ω → ℝ) :
    (∑ z : Pair f F, u.weight f F z * g z.val.1) = ∑ x, u.p x * g x := by
  rw [u.double f F (fun x _ => g x)]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ y, (if matchOn f F x y then u.p y else 0) *
        (u.p x * g x / u.mass f F x) := by
      apply Finset.sum_congr rfl
      intro y _
      split <;> ring
    _ = _ := by
      rw [← Finset.sum_mul]
      change u.mass f F x * (u.p x * g x / u.mass f F x) = _
      exact mul_div_cancel₀ _ (u.live f F x).ne'

lemma snd (g : Ω → ℝ) :
    (∑ z : Pair f F, u.weight f F z * g z.val.2) = ∑ x, u.p x * g x := by
  rw [u.double f F (fun _ y => g y),Finset.sum_comm,← u.fst f F g,
    u.double f F (fun x _ => g x)]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : matchOn f F y x
  · rw [if_pos h,if_pos h.symm,mul_comm (u.p y),u.invariant _ h]
  · rw [if_neg h,if_neg (fun k => h k.symm)]

def glued : Law (Pair f F) where
  p := u.weight f F
  pos z := div_pos (mul_pos (u.pos _) (u.pos _)) (u.live _ _ _)
  total := by simpa [u.total] using u.fst f F (fun _ => 1)

lemma rectangle {A B' : Set α} (ha : F ⊆ A) (hb : F ⊆ B') (z : Pair f F) :
    (∑ t : Pair f F, if matchOn f A z.val.1 t.val.1 ∧ matchOn f B' z.val.2 t.val.2
      then (u.glued f F).p t else 0) =
    u.mass f A z.val.1 * u.mass f B' z.val.2 / u.mass f F z.val.1 := by
  let g : Ω → Ω → ℝ := fun x y =>
    if matchOn f A z.val.1 x ∧ matchOn f B' z.val.2 y then 1 else 0
  have e := u.double f F g
  have a : (∑ t : Pair f F, if matchOn f A z.val.1 t.val.1 ∧ matchOn f B' z.val.2 t.val.2
      then (u.glued f F).p t else 0) = ∑ t : Pair f F, u.weight f F t * g t.val.1 t.val.2 := by
    simp [g,glued,mul_ite]
  rw [a,e,div_eq_mul_inv]
  conv_rhs => lhs; unfold mass; rw [Finset.sum_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : matchOn f A z.val.1 x
  · by_cases hy : matchOn f B' z.val.2 y
    · have p := hx.mono ha
      have rel : matchOn f F x y := (p.symm.trans z.property).trans (hy.mono hb)
      simp [rel,g,hx,hy,u.invariant f p,div_eq_mul_inv]
    · simp [g,hy]
  · simp [g,hx]

end
end GuardedDuality.Law
