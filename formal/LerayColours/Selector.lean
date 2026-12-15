import LerayColours.Ranks

/-! At the last bidegree, subtract a multiple of a closed column, not of a basis row. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

lemma Rect.selector (h : Rect a P Q n z) (hl : Leads d z s t) :
    ∃ f : Co V k, Carry P f ∧ Degree (#s) f ∧ eps k s * f s = 1 ∧
      (∀ u, f u ≠ 0 → z u t ≠ 0) ∧ (#s = d → Cycle a P f) := by
  by_cases hi : #s = d
  · obtain ⟨cc,dc,zc⟩ := h.col hl.1 (hl.high hi.ge)
    let f : Co V k := fun u => z u t / (eps k s * z s t)
    have hn (u) (he : f u ≠ 0) : z u t ≠ 0 := by
      intro hz
      exact he (by simp [f,hz])
    refine ⟨f,fun u he => cc _ (hn _ he),fun u he => dc _ (hn _ he),?_,hn,?_⟩
    · rw [show f s = _ from rfl,←mul_div_assoc,div_self (mul_ne_zero (eps_ne k s) hl.1)]
    intro _ u hu
    have he : a.δ f u = a.δ (column z t) u / (eps k s * z s t) := by
      simp only [Arrow.δ,f,column,div_eq_mul_inv,sum_mul,mul_assoc]
    rw [he,zc _ hu,zero_div]
  let f : Co V k := fun u => if u = s then (eps k s)⁻¹ else 0
  have he (u) (hu : f u ≠ 0) : u = s := by_contra fun hn => hu (if_neg hn)
  refine ⟨f,fun u hu => ?_,fun u hu => congrArg _ (he _ hu),?_,fun u hu => ?_,fun e => (hi e).elim⟩
  · rw [he _ hu]
    exact (h.inside _ _ hl.1).1
  · simp [f,eps_ne]
  rw [he _ hu]
  exact hl.1

end LerayColours
