import Pruning.Lottery

/-! Independent copies of a finite lottery on each branch. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

namespace Mix
variable {I A : Type}

theorem independent_on (s : Finset I) (a : A) (P : I → A → Prop)
    (D : I → Mix A) (h : ∀ i, (D i).all (P i)) :
    ∃ L : Mix (I → A), L.all (fun x => ∀ i ∈ s, P i (x i)) ∧
      (∀ i ∈ s, ∀ f, L.avg (fun x => f (x i)) = (D i).avg f) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ f g,
        L.avg (fun x => f (x i) * g (x j)) = (D i).avg f * (D j).avg g) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.sure (fun _ => a),fun _ hi => False.elim (notMem_empty _ hi),
      fun _ hi => False.elim (notMem_empty _ hi),fun _ hi => False.elim (notMem_empty _ hi)⟩
  | insert k s nk ih =>
    obtain ⟨L,hL,h1,h2⟩ := ih
    refine ⟨(D k).bind (fun z => L.map (fun x => Function.update x k z)),?_,?_,?_⟩
    · refine comp (h k) fun z hz => change hL fun x hx i hi => ?_
      rcases mem_insert.mp hi with rfl|hi
      · simpa using hz
      · rw [Function.update_of_ne (show i ≠ k by grind)]; exact hx i hi
    · intro i hi f
      rw [bind_avg]
      rcases mem_insert.mp hi with hi|hi
      · subst i
        simp only [map_avg,Function.update_self,const]
      · have ik : i ≠ k := by grind
        simp only [map_avg,Function.update_of_ne ik,h1 i hi f,const]
    · intro i hi j hj hij f g
      rw [bind_avg]
      rcases mem_insert.mp hi with hi|hi
      · subst i
        have js := (mem_insert.mp hj).resolve_left (Ne.symm hij)
        simp only [map_avg,Function.update_self,Function.update_of_ne (Ne.symm hij),
          left,h1 j js g,right]
      · have ik : i ≠ k := by grind
        rcases mem_insert.mp hj with hj|hj
        · subst j
          simp only [map_avg,Function.update_self,Function.update_of_ne ik,
            right,h1 i hi f,left]
        · have jk : j ≠ k := by grind
          simp only [map_avg,Function.update_of_ne ik,Function.update_of_ne jk,
            h2 i hi j hj hij f g,const]

theorem independent [Fintype I] (a : A) (P : I → A → Prop)
    (D : I → Mix A) (h : ∀ i, (D i).all (P i)) :
    ∃ L : Mix (I → A), L.all (fun x => ∀ i, P i (x i)) ∧
      (∀ i f, L.avg (fun x => f (x i)) = (D i).avg f) ∧
      (∀ i j, i ≠ j → ∀ f g,
        L.avg (fun x => f (x i) * g (x j)) = (D i).avg f * (D j).avg g) := by
  simpa only [mem_univ,forall_true_left] using independent_on univ a P D h
end Mix

end Pruning
