import LerayColours.Chart
import LerayColours.Mask

/-! Cardinality-graded vanishing shifts by the number of mandatory labels. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {k : Type*} [Field k]
  {P : Family V} {n d : ℕ}

namespace Chart
variable (c : Chart V W)

variable (a : Arrow W k)

lemma chain {g : Co W k} (hg : Carry (c.push P) g) (s : Finset V) :
    a.δ g (c.lift s) = (c.pull a).δ (g ∘ c.lift) s := by
  apply c.formula
  intro y hy
  exact hg.out fun h => notMem_erase _ _ (c.seed h hy)

def send (P : Family V) (f : Co V k) : Co W k := mask (c.push P) (f ∘ c.undo)

omit [DecidableEq V] in
lemma put (P : Family V) (f : Co V k) : Carry (c.push P) (c.send P f) := cut_in _ _

lemma get {f : Co V k} (hf : Carry P f) : c.send P f ∘ c.lift = f := by
  funext s
  by_cases hs : s ∈ P
  · simp [send,mask,hs]
  exact (mask_no (mt c.mem.mp hs)).trans (hf.out hs).symm

lemma up (h : Van (c.pull a) P n) : Van a (c.push P) (n+#c.B) := by
  intro f cf df zf
  have hh (s) (hs : (f ∘ c.lift) s ≠ 0) := c.mem.mp (cf _ hs)
  have hd : Degree n (f ∘ c.lift) := by
    intro s hs
    have he := df (c.lift s) hs
    rw [c.size] at he
    omega
  obtain ⟨g,cg,eg⟩ := h _ hh hd (fun s hs =>
    (c.chain a cf s).symm.trans (zf _ (c.mem.mpr hs)))
  refine ⟨c.send P g,c.put _ _,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  rw [c.chain a (c.put P g),c.get cg,eg _ hs]
  rfl

lemma down (h : Van a (c.push P) (n+#c.B)) : Van (c.pull a) P n := by
  intro f cf df zf
  have hd : Degree (n+#c.B) (c.send P f) := by
    intro t ht
    obtain ⟨s,_,rfl⟩ := c.put P f t ht
    rw [c.size,df s (by rw [←c.get cf]; exact ht)]
  have hz : Cycle a (c.push P) (c.send P f) := by
    rintro _ ⟨s,hs,rfl⟩
    rw [c.chain a (c.put _ _),c.get cf,zf _ hs]
  obtain ⟨g,cg,eg⟩ := h _ (c.put P f) hd hz
  refine ⟨g ∘ c.lift,fun _ he => c.mem.mp (cg _ he),?_⟩
  intro s hs
  rw [← c.chain a cg,eg _ (c.mem.mpr hs)]
  exact congrFun (c.get cf) s

end Chart

end LerayColours
