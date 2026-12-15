import ValuedHulls.Volume

/-! An elementary colour shear and invariance under adding entries in an already full block. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {C I R : Type*} [Fintype C] [Fintype I] [DecidableEq C]
  [DecidableEq I] [CommRing R]

def shear (c b : C) (J : Finset I) (w : C × I → C × I → R) (x y : C × I) :=
  if y.1 = c ∧ y.2 ∈ J then w x y - w x (b,y.2) else w x y

lemma vol_shear {c b : C} (hcb : c ≠ b) (J : Finset I) (w : C × I → C × I → R) :
    volume (shear c b J w) = volume w := by
  induction J using Finset.induction_on with
  | empty =>
    rw [show shear c b ∅ w = w by ext; simp [shear]]
  | @insert i J hi ih =>
    let M := array (shear c b J w)
    have h : array (shear c b (insert i J) w) =
        M.updateRow (c,i) (M (c,i) + (-1:R) • M (b,i)) := by
      ext y x
      by_cases e : y = (c,i)
      · subst y
        simp [M,shear,hcb.symm,hi,sub_eq_add_neg]
      rw [Matrix.updateRow_ne e]
      have hh : ¬ (y.1 = c ∧ y.2 = i) := fun h => e (Prod.ext h.1 h.2)
      by_cases hy : y.1 = c
      · have h' : y.2 ≠ i := fun a => hh ⟨hy,a⟩
        simp [M,shear,hy,h']
      simp [M,shear,hy]
    have hn : (c,i) ≠ (b,i) := fun e => hcb (Prod.mk.inj e).1
    rw [volume,h,Matrix.det_updateRow_add_smul_self _ hn]
    exact ih

lemma full_block (b : C) (s : Finset (C × I)) (hs : #s = Fintype.card I)
    (w w' : C × I → C × I → R)
    (hb : ∀ x ∈ s, ∀ i : C × I, i.1 ≠ b → w x i = 0)
    (hw : ∀ x ∈ s, w' x = w x)
    (he : ∀ x, ∀ i : C × I, i.1 ≠ b → w' x i = w x i) :
    volume w' = volume w := by
  suffices ∀ S : Finset (C × I), ∀ z : C × I → C × I → R,
      (∀ x ∈ s, z x = w x) → (∀ x, ∀ i : C × I, i.1 ≠ b → z x i = w x i) →
      (∀ x ∉ S, z x = w x) → volume z = volume w by
    exact this univ w' hw he (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    rw [funext fun x => hz x (by simp)]
  | @insert a S hS ih =>
    intro z hz he' hout
    by_cases ha : a ∈ s
    · apply ih z hz he'
      intro x hx
      by_cases ex : x = a
      · exact ex.symm ▸ hz a ha
      exact hout x (by simp [hx,ex])
    let u := z a - w a
    have h₁ : volume (Function.update z a u) = 0 := by
      apply overload _ b (insert a s) (by rw [card_insert_of_notMem ha,hs]; omega)
      intro x hx i hi
      rcases mem_insert.mp hx with rfl | hm
      · simp [u,he' _ _ hi]
      have hh : x ≠ a := by rintro rfl; exact ha hm
      rw [Function.update_of_ne hh,hz x hm,hb x hm i hi]
    rw [expand z a u (w a) (by simp [u]),h₁,zero_add]
    apply ih
    · intro x hx
      have hh : x ≠ a := by rintro rfl; exact ha hx
      rw [Function.update_of_ne hh,hz x hx]
    · intro x i hi
      by_cases hx : x = a
      · subst x
        simp
      rw [Function.update_of_ne hx,he' _ _ hi]
    intro x hx
    by_cases e : x = a
    · subst x
      simp
    rw [Function.update_of_ne e,hout x (by simp [hx,e])]

end ValuedHulls
