import LerayColours.Arrows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Pair the two orders of erasing two labels; valid also in characteristic two. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

lemma Arrow.square (a : Arrow V k) (f : Co V k) (s : Finset V) :
    a.δ (a.δ f) s = 0 := by
  simp only [δ,mul_sum,← mul_assoc]
  rw [sum_sigma']
  apply sum_involution (fun i _ => ⟨i.2,i.1⟩)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    dsimp at *
    rw [a.skew s x y hx hy (Ne.symm hn),erase_right_comm,neg_mul,neg_add_cancel]
  · rintro ⟨x,y⟩ h _
    intro he
    exact ne_of_mem_erase (mem_sigma.mp h).2 (congrArg Sigma.fst he)
  · rintro ⟨x,y⟩ _
    rfl
  · rintro ⟨x,y⟩ h
    simp only [mem_sigma,mem_erase] at *
    exact ⟨h.2.2, Ne.symm h.2.1, h.1⟩

end LerayColours
