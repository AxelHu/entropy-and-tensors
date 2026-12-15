import ToleranceTrees.Collapse

/-! Running intersection scans. A new bag attached at one old bag can be used as a new root. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

def Link (y p : Finset V) (R : Family V) :=
  ∀ z ∈ R, y ∩ z ⊆ p

inductive Scan : Family V → Family V → Prop where
  | done (R : Family V) : Scan R ∅
  | step {R P : Family V} {y p : Finset V}
      (hp : p ∈ R) (hy : Link y p R) (tail : Scan (insert y R) P) :
      Scan R (insert y P)

def Rooted (P : Family V) := ∀ x ∈ P, Scan {x} P

variable {R P : Family V} {x p : Finset V}

lemma Scan.append (h : Scan R P) (hp : p ∈ R ∪ P) (hx : Link x p (R ∪ P)) :
    Scan R (insert x P) := by
  induction h with
  | done R =>
    rw [union_empty] at hp hx
    exact .step hp hx (.done _)
  | @step R P y q hq hy ht ih =>
    rw [insert_comm x y]
    rw [union_insert,← insert_union] at hp hx
    exact .step hq hy (ih hp hx)

lemma Scan.attach (h : Scan R P) (hp : p ∈ R) (hx : Link x p P) :
    Scan (insert x R) P := by
  induction h with
  | done => exact .done _
  | @step R P y q hq hy ht ih =>
    refine .step (mem_insert_of_mem hq) ?_ ?_
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · intro v hv
        have h' := hx y (mem_insert_self _ _) (show v ∈ z ∩ y by rwa [inter_comm])
        exact hy p hp (mem_inter.mpr ⟨(mem_inter.mp hv).1,h'⟩)
      exact hy _ hz
    rw [insert_comm]
    exact ih (mem_insert_of_mem hp) (fun z hz => hx z (mem_insert_of_mem hz))

lemma Rooted.add (h : Rooted P) (hp : p ∈ P) (hx : Link x p P) :
    Rooted (insert x P) := by
  intro y hy
  rcases mem_insert.mp hy with he | hy
  · subst y
    refine .step (mem_singleton_self x) (by intro z hz; rw [mem_singleton.mp hz]; simp) ?_
    rw [insert_eq_of_mem (mem_singleton_self x)]
    have ht := (h p hp).attach (mem_singleton_self p) hx
    rw [show ({x,p} : Family V) = {p,x} by ext; simp [or_comm]] at ht
    have ha : Scan {x} (insert p P) :=
      .step (mem_singleton_self x)
        (by intro z hz; rw [mem_singleton.mp hz]; exact inter_subset_right) ht
    rwa [insert_eq_of_mem hp] at ha
  have hs : ({y} : Family V) ∪ P = P := union_eq_right.mpr (singleton_subset_iff.mpr hy)
  exact (h y hy).append (p:=p) (by rwa [hs]) (by rwa [hs])

lemma Rooted.single (x : Finset V) : Rooted {x} := by
  intro y hy
  rw [mem_singleton.mp hy]
  exact .step (mem_singleton_self x)
    (by intro z hz; exact inter_subset_left) (.done _)

end ToleranceTrees
