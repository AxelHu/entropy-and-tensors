import CountableCorner.Shift

/-! Approximation by small endomorphisms forces local comparability. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}
open Shift

lemma inside_of_not_div {x y : R} (k : ¬ Div m x y) : x ∈ m := by
  by_contra t
  exact k ⟨x,t,dvd_mul_right _ _⟩

lemma Approx.arithmetic (h : Approx R) : Arithmetic R := by
  intro m hm x y
  by_contra j
  have k : ¬Div m x y ∧ ¬Div m y x := not_or.mp j
  obtain ⟨f,n,g,hf⟩ := h.row (rows x y)
  let b := v (rows x y)
  choose c u z using fun i => show ∃ c, q (rows x y) c = f (b i) ∧
    ∀ j ≥ n, c j = 0 from hf (b i)
  have d (i) : c i i - 1 ∈ m := by
    induction i with
    | zero =>
      have l : c 0 - gen R 0 ∈ rel (rows x y) := by
        rw [←Submodule.Quotient.mk_eq_zero]
        change q _ (_ - _) = (0 : Label (rows x y))
        rw [map_sub,u]
        exact sub_eq_zero.mpr g
      obtain ⟨a,b,_,t,_⟩ := linked _ _ l 0
      rw [Finsupp.sub_apply,show gen R (0:ℕ) 0 = 1 by simp [gen]] at t
      rw [t]
      exact m.sub_mem (m.mul_mem_right _ (inside_of_not_div k.2))
        (m.mul_mem_right _ (inside_of_not_div k.1))
    | succ i ih =>
      have l : y • c i - x • c (i+1) ∈ rel (rows x y) := by
        rw [←Submodule.Quotient.mk_eq_zero]
        change q _ (_ - _) = (0 : Label (rows x y))
        rw [map_sub,map_smul,map_smul,u,u,←map_smul f,←map_smul f,←map_sub]
        have t := q_rel (rows x y) i
        rw [rows,map_sub,map_smul,map_smul] at t
        exact (congrArg f t).trans (map_zero f)
      simpa using m.add_mem (along x y k.1 k.2 l i) ih
  have a := d n
  rw [z _ _ le_rfl,zero_sub] at a
  exact hm.isPrime.one_notMem (neg_mem_iff.mp a)
end
end CountableCorner
