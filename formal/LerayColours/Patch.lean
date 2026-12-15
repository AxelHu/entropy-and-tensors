import LerayColours.Lift

/-! Two filtration moves, using the graded part of a primitive. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

lemma Fill.component (hf : Fill a P f) (df : Degree n f) :
    ∃ g : Co V k, Carry P g ∧ Degree (n-1) g ∧ Degree n (a.δ g) ∧
      ∀ s ∈ P, a.δ g s = f s := by
  obtain ⟨g,cg,eg⟩ := hf
  let g' := mask {s : Finset V | #s+1 = n} g
  have hd (s) (hs : g' s ≠ 0) : #s+1 = n := cut_in _ g s hs
  have hδ : Degree n (a.δ g') := by
    intro s hs
    by_contra hn
    refine hs (a.vac fun x hx => ?_)
    by_contra he
    have hh := hd (s.erase x) he
    rw [card_erase_of_mem hx] at hh
    have := card_pos.mpr ⟨x,hx⟩
    omega
  refine ⟨g',cg.cut _,fun s hs => by have := hd s hs; omega,hδ,?_⟩
  intro s hs
  by_cases hn : #s = n
  · rw [← eg _ hs]
    apply a.agree
    intro x hx
    apply mask_yes
    change #(s.erase x)+1 = n
    rw [card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩
    omega
  rw [hδ.miss hn,df.miss hn]

lemma Cycle.subtract (zf : Cycle a Q f) (hQ : Middle Q) (cg : Carry Q g) :
    Cycle a Q (f - mask Q (a.δ g)) := by
  intro s hs
  rw [a.sub,zf _ hs,cg.comm hQ hs,sub_zero]

lemma Fill.restore (cg : Carry Q g)
    (hf : Fill a Q (f - mask Q (a.δ g))) : Fill a Q f := by
  obtain ⟨u,cu,eu⟩ := hf
  refine ⟨u + g,cu.add cg,fun s hs => ?_⟩
  rw [a.add,eu _ hs,Pi.sub_apply,mask_yes hs,sub_add_cancel]

lemma Van.glue (hQ : Middle Q) (h : Initial P Q)
    (hv : Van a P n) (hw : Van a (Q \ P) n) : Van a Q n := by
  intro f cf df zf
  obtain ⟨g,cg,_,dδ,eg⟩ := (hv _ (cut_in _ _) (df.cut P)
    (zf.restrict cf h)).component (df.cut P)
  have c' : Carry Q g := cg.mono h.1
  have hb : Carry (Q \ P) (f - mask Q (a.δ g)) :=
    (cf.sub (cut_in _ _)).diff (fun s hs => by
      rw [Pi.sub_apply,mask_yes (h.1 hs),eg _ hs,mask_yes hs,sub_self])
  obtain ⟨u,cu,eu⟩ := hw _ hb (df.sub (dδ.cut Q))
    (fun _ hs => zf.subtract hQ c' _ hs.1)
  refine Fill.restore c' ⟨u,cu.mono fun _ hs => hs.1,fun s hs => ?_⟩
  by_cases hp : s ∈ P
  · rw [cu.free h hp,hb.out (fun e => e.2 hp)]
  exact eu _ ⟨hs,hp⟩

end LerayColours
