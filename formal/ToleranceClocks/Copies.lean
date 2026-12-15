import ToleranceClocks.Parallel
import Mathlib.Data.Fintype.EquivFin

/-! Preimages along arbitrary functions retain the same price. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V W : Type} [DecidableEq V] [Fintype W] {K : Family V} {d : ℕ}

def copies (f : W → V) (K : Family V) :=
  univ.filter fun S : Finset W => S.image f ∈ K

@[simp] lemma copies_mem {f : W → V} {S : Finset W} :
    S ∈ copies f K ↔ S.image f ∈ K := by simp [copies]

theorem parallel (h : Presented K d) (f : W → V) : Presented (copies f K) d := by
  obtain ⟨c,hc⟩ := h
  let u (x : W) := (Fintype.equivFin W x).val
  have hu : Function.Injective u := Fin.val_injective.comp (Fintype.equivFin W).injective
  have hk : Closed (copies f K) := by
    intro S T hs ht
    exact copies_mem.mpr (hc.closed (image_mono _ hs) (copies_mem.mp ht))
  apply build hk (stamp c f u) (stamp_mono c f u)
  · intro S hs T e
    exact copies_mem.mpr (hc.stable _ (copies_mem.mp hs) _ ((stamp_eq _ _ _ _ _).mp e).1)
  intro S
  let i := c.score (S.image f)
  refine ⟨firsts f u (c.lo i) S,cap f u (c.lo i) (c.hi i) S,?_,?_,?_⟩
  · intro T
    rw [stamp_eq,c.read]
    exact rep_interval hu (c.locate (S:=S.image f) rfl).1 _ _
  · intro hs
    exact (count_firsts hu _ _ _).trans (hc.cheap _ (copies_mem.mp hs))
  exact (count_firsts hu _ _ _).trans (hc.cost _)

#print axioms parallel

end ToleranceClocks
