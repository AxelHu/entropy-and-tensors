import LerayColours.Selector
import LerayColours.Columns

/-! Use a vertical primitive on the leading low row, respecting the horizontal cocycles at the apex. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

lemma Rect.low (h : Rect a P Q n z) (hp : Middle P) (hq : Middle Q)
    (hb : Bound k Q m) (hn : d + m < n) (hl : Leads d z s t) (hd : #s ≤ d) :
    Falls a P Q n d z s t := by
  have hn' := h.size _ _ hl.1
  obtain ⟨c,dd,hc⟩ := h.row hl.1 (fun u v e => (hl.low hd u v e).1)
  obtain ⟨g,cg,dg,_,eg⟩ := (hb a _ (show m < #t by omega) _ c dd hc).component dd
  obtain ⟨f,cf,df,ef,nf,zf⟩ := h.selector hl
  apply pure_move h hp hq cf cg df dg (by omega)
  intro u v he
  by_cases hu : priority d u < priority d s
  · exact .inl hu
  have hw := (h.subtract hp hq cf cg df dg (by omega)).inside _ _ he
  have hf : a.δ f u = 0 := by
    by_cases hi : #s = d
    · exact zf hi _ hw.1
    apply (df.step a).miss
    unfold priority at hu
    split_ifs at hu <;> omega
  rw [Pi.sub_apply,Pi.sub_apply,step_product a cf cg,mask_yes hw.1,hf,zero_mul,zero_add,
    mask_yes hw.2,eg _ hw.2] at he
  have hne : u ≠ s := by
    rintro rfl
    exact he (by rw [ef,one_mul,sub_self])
  have key_ne (e : #u ≤ d) : key d u v ≠ key d s t := by
    intro hk
    apply hne
    simpa only [key,if_neg (not_lt.mpr e),if_neg (not_lt.mpr hd)] using congrArg Prod.snd hk
  by_cases hf' : f u = 0
  · rw [hf',mul_zero,zero_mul,sub_zero] at he
    exact .inr (.inl ⟨he,key_ne (hl.low hd _ _ he).2⟩)
  have hu' := (hl.low hd _ _ (nf u hf')).2
  exact .inr (.inr ⟨t,nf u hf',by simp [key,not_lt.mpr hu'],key_ne hu'⟩)

end LerayColours
