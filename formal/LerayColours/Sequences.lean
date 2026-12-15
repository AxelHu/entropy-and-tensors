import LerayColours.Patch

/-! Exact sequences of a triple, including an immediate relative Mayer–Vietoris inequality. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

lemma Van.right (hQ : Middle Q) (h : Initial P Q)
    (hv : Van a Q (n+1)) (hw : Van a P n) : Van a (Q \ P) (n+1) := by
  intro f cf df zf
  have c' : Carry Q f := cf.mono fun _ e => e.1
  have z' : Cycle a Q f := by
    intro s hs
    by_cases hp : s ∈ P
    · exact cf.free h hp
    exact zf s ⟨hs,hp⟩
  obtain ⟨g,cg,dg,_,eg⟩ := (hv f c' df z').component df
  have zg : Cycle a P (mask P g) := by
    intro s hs
    rw [h.comm cg hs,eg _ (h.1 hs),cf.out (fun e => e.2 hs)]
  obtain ⟨u,cu,eu⟩ := hw _ (cut_in P g) (dg.cut P) zg
  refine ⟨g - mask Q (a.δ u),(cg.sub (cut_in _ _)).diff ?_,?_⟩
  · intro s hs
    rw [Pi.sub_apply,mask_yes (h.1 hs),eu _ hs,mask_yes hs,sub_self]
  intro s hs
  rw [a.sub,eg _ hs.1,(cu.mono h.1).comm hQ hs.1,sub_zero]

lemma Bound.mono (h : Bound k P d) (e : d ≤ n) : Bound k P n :=
  fun a m hm => h a m (e.trans_lt hm)

lemma Bound.left (hQ : Middle Q) (h : Initial P Q)
    (hv : Bound k Q d) (hw : Bound k (Q \ P) (d+1)) : Bound k P d :=
  fun a n hn => Van.left hQ h (hv a n hn) (hw a (n+1) (by omega))

lemma Bound.glue (hQ : Middle Q) (h : Initial P Q)
    (hv : Bound k P d) (hw : Bound k (Q \ P) d) : Bound k Q d :=
  fun a n hn => Van.glue hQ h (hv a n hn) (hw a n hn)

lemma Bound.right (hQ : Middle Q) (h : Initial P Q)
    (hv : Bound k Q (d+1)) (hw : Bound k P d) : Bound k (Q \ P) (d+1) := by
  rintro a (_|n) hn
  · omega
  exact Van.right hQ h (hv a _ hn) (hw a n (by omega))

lemma Bound.empty (k : Type*) [Field k] (d : ℕ) : Bound k (∅ : Family V) d := by
  intro a n hn f cf _ _
  exact ⟨f,cf,fun _ hs => hs.elim⟩

end LerayColours
