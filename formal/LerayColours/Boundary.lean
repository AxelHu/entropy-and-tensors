import LerayColours.Intersection

/-! The augmented cohomology class of a simplex boundary, in all characteristics. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

lemma top_class (a : Arrow V k) (A : Finset V) :
    ¬Van a {A} (#A) := by
  let f : Co V k := fun s => if s = A then 1 else 0
  have cf : Carry {A} f := fun s hs => by_contra fun hn => hs (if_neg hn)
  have ze (g : Co V k) (cg : Carry {A} g) : a.δ g A = 0 := by
    apply a.vac
    intro x hx
    exact cg.out (fun he => notMem_erase x A (by rw [show A.erase x = A from he]; exact hx))
  intro h
  have df : Degree (#A) f := fun s hs => congrArg Finset.card (show s = A from cf _ hs)
  obtain ⟨g,cg,eg⟩ := h f cf df (by rintro _ rfl; exact ze _ cf)
  have hh := eg A rfl
  rw [ze _ cg] at hh
  exact zero_ne_one (hh.trans (if_pos rfl))

def shell (V : Type*) [Fintype V] : Family V := {s | s ≠ univ}

omit [DecidableEq V] in
lemma shell_lower [Fintype V] : Lower (shell V) := by
  intro s t h ht e
  apply ht
  exact eq_univ_of_forall fun x => h (by rw [show s = univ from e]; exact mem_univ _)

lemma boundary_class [Fintype V] (k : Type*) [Field k] (h : Fintype.card V = n+1) (hd : d < n) :
    ¬Regular k (shell V) d := by
  intro he
  let a : Arrow V k := Arrow.ordinary
  have hv := Van.right (Lower.box univ).middle (shell_lower.initial (box univ))
    (show Van a (box univ) (n+1) by
      simpa using Regular.full (V:=V) k univ a (n+1) (by omega)) (he univ a n hd)
  have hh : (box univ \ (shell V ∩ box univ)) = ({univ} : Family V) := by
    ext; simp [shell]
  rw [hh,← h,←card_univ] at hv
  exact top_class a univ hv

#print axioms top_class

end LerayColours
