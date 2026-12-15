import LerayColours.Patch

/-! Eliminate an acyclic coordinate by matching a face with its extension at a pivot. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

def Toggle (P : Family V) (x : V) := ∀ s, insert x s ∈ P ↔ s ∈ P

lemma Toggle.van (h : Middle P) {x : V} (hx : Toggle P x) (a : Arrow V k)
    (n : ℕ) : Van a P n := by
  intro f cf _ zf
  let g : Co V k := fun s =>
    if x ∈ s then 0 else f (insert x s) / a.c (insert x s) x
  have cg : Carry P g := by
    intro s hs
    by_contra he
    apply hs
    simp [g,cf.out (mt (hx s).mp he)]
  let u := f - mask P (a.δ g)
  have cu : Carry P u := cf.sub (cut_in _ _)
  have zu : Cycle a P u := zf.subtract h cg
  have hu (s : Finset V) (hh : x ∈ s) : u s = 0 := by
    by_cases hs : s ∈ P
    · have e : a.δ g s = a.c s x * g (s.erase x) := by
        apply a.single hh
        intro y _ hy
        simp [g,mem_erase.mpr ⟨Ne.symm hy,hh⟩]
      dsimp [u]
      rw [mask_yes hs,e]
      simp only [g,notMem_erase,if_false,insert_erase hh]
      rw [mul_div_cancel₀ _ (a.nz _ _ hh),sub_self]
    exact cu.out hs
  have hu' (s : Finset V) (hs : s ∈ P) : u s = 0 := by
    by_cases hh : x ∈ s
    · exact hu s hh
    have z := zu _ ((hx s).mpr hs)
    rw [a.single (mem_insert_self x s) (fun y _ hy =>
      hu _ (mem_erase.mpr ⟨Ne.symm hy,mem_insert_self _ _⟩)),erase_insert hh] at z
    exact (mul_eq_zero.mp z).resolve_left (a.nz _ _ (mem_insert_self _ _))
  refine ⟨g,cg,fun s hs => ?_⟩
  have e := hu' s hs
  dsimp [u] at e
  rw [mask_yes hs,sub_eq_zero] at e
  exact e.symm

lemma Toggle.bound (h : Middle P) {x : V} (hx : Toggle P x) (k : Type*) [Field k] (d : ℕ) :
    Bound k P d := fun a n _ => hx.van h a n

end LerayColours
