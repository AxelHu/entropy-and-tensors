import CountableCorner.Baer

/-! Scalar extension from countable graphs includes orthogonal patching. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {U : Submodule R (R × R)}


lemma Baer.paste (h : Baer R) : Paste R := by
  intro e p a
  have g : GraphLike (graph e a) := by
    intro z hz k
    have d : ∀ n, e n*z.2 = 0 := by intro n;rw [at_graph e a p _ hz,k,mul_zero,zero_mul]
    suffices ∀ y ∈ graph e a, ∃ t : R, t*y.2=y.2 ∧ t*z.2 = 0 by
      obtain ⟨_,u,v⟩ := this z hz
      exact u.symm.trans v
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      exact ⟨e n,by dsimp;rw [← mul_assoc,p.square],d _⟩
    | zero => exact ⟨0,by simp,zero_mul _⟩
    | add v w _ _ f g =>
      obtain ⟨s,fs,t⟩ := f
      obtain ⟨r,gr,u⟩ := g
      refine ⟨s+r-s*r,?_,by rw [sub_mul,add_mul,mul_assoc,u,t,mul_zero,zero_add,sub_self]⟩
      simp only [Prod.snd_add,mul_add,sub_mul,add_mul,mul_right_comm s r v.2,
        mul_assoc s r w.2,fs,gr]
      ring
    | smul r v _ f =>
      obtain ⟨s,u,v⟩ := f
      exact ⟨s,by rw [Prod.smul_snd,smul_eq_mul,mul_left_comm,u],v⟩
  obtain ⟨t,l⟩ := h (graph e a) ⟨_,rfl⟩ g
  exact ⟨t,fun n => l _ (subset_span (Set.mem_range_self n))⟩
end
end CountableCorner
