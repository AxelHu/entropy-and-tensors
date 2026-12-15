import LerayColours.Ranks

/-! A high column can be filled without creating any column of equal or greater priority. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

lemma pure_move (h : Rect a P Q n z) (hp : Middle P) (hq : Middle Q)
    (cf : Carry P f) (cg : Carry Q g) (df : Degree i f) (dg : Degree j g)
    (hn : i+j+1=n) (pr : Progress d z (z - step a P Q (product f g)) s t) :
    Falls a P Q n d z s t :=
  ⟨_,h.subtract hp hq cf cg df dg hn,pr,
    fun h' => h'.add ⟨product f g,Supported.prod cf cg,rfl⟩⟩

lemma Rect.high (h : Rect a P Q n z) (hp : Middle P) (hq : Middle Q)
    (ha : Bound k P d) (hl : Leads d z s t) (hd : d < #s) : Falls a P Q n d z s t := by
  obtain ⟨c,dd,hc⟩ := h.col hl.1 (hl.high hd.le)
  obtain ⟨f,cf,df,_,ef⟩ := (ha a _ hd _ c dd hc).component dd
  let g : Co V k := fun v => if v = t then 1 else 0
  have ge (v) (e : g v ≠ 0) : v = t := by_contra fun hn => e (if_neg hn)
  have cg : Carry Q g := fun v he => (ge v he).symm ▸ (h.inside _ _ hl.1).2
  have dg : Degree (#t) g := fun v he => congrArg _ (ge v he)
  have hn := h.size _ _ hl.1
  apply pure_move h hp hq cf cg df dg (by omega)
  intro u v he
  by_cases hu : priority d u < priority d s
  · exact .inl hu
  have hs : #s ≤ #u := by
    unfold priority at hu
    split_ifs at hu <;> omega
  have hz : f u = 0 := df.miss (by omega)
  have hw := (h.subtract hp hq cf cg df dg (by omega)).inside _ _ he
  rw [Pi.sub_apply,Pi.sub_apply,step_product a cf cg,hz,mul_zero,zero_mul,add_zero,
    mask_yes hw.1,ef u hw.1] at he
  have hv : v ≠ t := by
    rintro rfl
    exact he (by simp [column,g])
  rw [show g v = 0 by exact if_neg hv,mul_zero,sub_zero] at he
  refine .inr (.inl ⟨he,?_⟩)
  intro hkey
  apply hv
  simpa only [key,if_pos hd,if_pos (hd.trans_le hs)] using congrArg Prod.snd hkey

end LerayColours
