import LerayColours.Mask

/-! The first exact-sequence move: lift a cocycle across a final piece. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

lemma Cycle.restrict (hf : Cycle a Q f) (cf : Carry Q f) (h : Initial P Q) :
    Cycle a P (mask P f) := by
  intro s hs
  rw [h.comm cf hs]
  exact hf _ (h.1 hs)

lemma Fill.restrict (hf : Fill a Q f) (h : Initial P Q) : Fill a P f := by
  obtain ⟨g,hg,he⟩ := hf
  exact ⟨mask P g,cut_in _ _,fun s hs => (h.comm hg hs).trans (he s (h.1 hs))⟩

omit [DecidableEq V] in
lemma Carry.diff (cf : Carry Q f) (h : ∀ s ∈ P, f s = 0) : Carry (Q \ P) f :=
  fun s hs => ⟨cf s hs,fun he => hs (h s he)⟩

lemma Carry.free (cf : Carry (Q \ P) f) (h : Initial P Q) {s} (hs : s ∈ P) :
    a.δ f s = 0 :=
  a.vac fun _ _ => cf.out (fun e => e.2 (h.2 (erase_subset _ _) e.1 hs))

lemma Van.through (hQ : Middle Q) (h : Initial P Q)
    (hv : ∀ u, Carry Q u → Degree n u → Cycle a Q u → Fill a P u) (hw : Van a (Q \ P) (n+1)) : Van a P n := by
  intro f cf df zf
  have ce : Carry Q f := cf.mono h.1
  have c' : Carry (Q \ P) (mask Q (a.δ f)) := (cut_in _ _).diff (by
    intro s hs
    rw [mask_yes (h.1 hs),zf _ hs])
  obtain ⟨g,cg,eg⟩ := hw _ c' ((df.step a).cut Q) (fun _ hs => ce.comm hQ hs.1)
  let g' := mask {s : Finset V | #s = n} g
  have cg' : Carry (Q \ P) g' := cg.cut _
  have dg' : Degree n g' := fun s hs => cut_in _ g s hs
  have z' : Cycle a Q (f - g') := by
    intro s hs
    rw [a.sub,sub_eq_zero]
    by_cases hn : #s = n+1
    · have hh : a.δ g' s = a.δ g s := by
        apply a.agree
        intro x hx
        exact mask_yes (show #(s.erase x) = n by rw [card_erase_of_mem hx,hn]; omega)
      rw [hh]
      by_cases hp : s ∈ P
      · rw [zf _ hp,cg.free h hp]
      rw [eg _ ⟨hs,hp⟩,mask_yes hs]
    rw [(df.step a).miss hn,(dg'.step a).miss hn]
  have cg'' : Carry Q g' := cg'.mono fun _ e => e.1
  obtain ⟨u,cu,eu⟩ := hv _ (ce.sub cg'') (df.sub dg') z'
  refine ⟨u,cu,fun s hs => ?_⟩
  rw [eu _ hs,Pi.sub_apply,cg'.out (fun e => e.2 hs),sub_zero]

lemma Van.left (hQ : Middle Q) (h : Initial P Q)
    (hv : Van a Q n) (hw : Van a (Q \ P) (n+1)) : Van a P n :=
  Van.through hQ h (fun _ c d z => (hv _ c d z).restrict h) hw

end LerayColours
