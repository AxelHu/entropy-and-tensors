import ValuedHulls.Magnitude
import ValuedHulls.Shear

/-! Move a prescribed set of columns between two colours by a single shear. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {C I R Γ : Type*} [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I]
  [CommRing R] {v : C × I → I → R} {h : R → Γ}
  {σ : C × I → C} {c b : C} {J : Finset (C × I)}

omit [Fintype C] [Fintype I] in
def mix (v : C × I → I → R) (σ : C × I → C) (c b : C) (J : Finset (C × I))
    (x : C × I) :=
  if x ∈ J then tag b (v x)
  else if σ x = b then tag b (v x) + tag c (v x) else paint v σ x

lemma mix_same (hσ : Balanced (Fintype.card I) σ) (hn : ∀ x, h (-x) = h x)
    (hcb : c ≠ b) (hJ : J ⊆ slots σ c) :
    h (volume (mix v σ c b J)) = h (volume (paint v σ)) := by
  let w := fun x => if x ∈ J then -paint v σ x else paint v σ x
  let z := shear c b univ (mix v σ c b J)
  rw [← vol_shear hcb univ, ← ignore_sign hn (paint v σ) J]
  apply congrArg h
  apply (full_block b (slots σ b) (hσ b) w z)
  · intro x hx i hi
    have he := mem_slots.mp hx
    have hm : x ∉ J := fun h => hcb ((mem_slots.mp (hJ h)).symm.trans he)
    simp [w,paint,tag,he,hm,hi]
  · intro x hx
    have he := mem_slots.mp hx
    have hm : x ∉ J := fun h => hcb ((mem_slots.mp (hJ h)).symm.trans he)
    funext i
    by_cases hi : i.1 = c
    · have hi' : i.1 ≠ b := hi ▸ hcb
      simp [w,z,shear,mix,paint,tag,hm,he,hi,hcb,hcb.symm]
    simp [w,z,shear,mix,paint,tag,hm,he,hi]
  intro x i hi
  by_cases hm : x ∈ J
  · have he := mem_slots.mp (hJ hm)
    by_cases hi' : i.1 = c <;>
      simp [w,z,shear,mix,paint,tag,hm,he,hi,hi',hcb]
  by_cases he : σ x = b
  · by_cases hi' : i.1 = c <;>
      simp [w,z,shear,mix,paint,tag,hm,he,hi,hi',hcb,hcb.symm]
  simp [w,z,shear,mix,paint,tag,hm,he,Ne.symm he]

end ValuedHulls
