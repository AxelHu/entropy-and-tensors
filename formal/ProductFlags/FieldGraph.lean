import ProductFlags.VectorJump
import Mathlib.Tactic

/-! The quadratic field graph and its exact storage span. -/

noncomputable section
open Module

namespace ProductFlags.FieldGraph

/-- Two graph sums are equal only for the same unordered pair. -/
theorem square_graph {D : Type*} [Field D] (h2 : (2:D)≠0)
    {a b c d : D} (hs : a+b=c+d) (hq : a^2+b^2=c^2+d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have twice : 2*(a*b)=2*(c*d) := by
    have e := congrArg (fun x : D => x^2) hs
    linear_combination e-hq
  have prod : a*b=c*d := mul_left_cancel₀ h2 twice
  have root : (a-c)*(a-d)=0 := by linear_combination a*hs-prod
  rcases mul_eq_zero.mp root with h|h
  · have e := sub_eq_zero.mp h
    exact Or.inl ⟨e,add_left_cancel (e ▸ hs)⟩
  · have e := sub_eq_zero.mp h
    have q : d+b=d+c := by simpa [e,add_comm c d] using hs
    exact Or.inr ⟨e,add_left_cancel q⟩

/-- Polarization shows squares span the full product space in odd
characteristic, with no assumption about the ambient field size. -/
theorem square_span {K D : Type*} [Field K] [Field D] [Algebra K D]
    (h2 : (2:K)≠0) (A : Submodule K D) :
    Submodule.span K (Set.range fun x : A => (x.val)^2)=A*A := by
  let S := Submodule.span K (Set.range fun x : A => x.val^2)
  have sq (x : D) (hx : x∈A) : x^2∈S :=
    Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  change S=A*A
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨x,rfl⟩
    simpa only [pow_two] using Submodule.mul_mem_mul x.property x.property
  · apply Submodule.mul_le.mpr
    intro x hx y hy
    have e : (x+y)^2-x^2-y^2∈S :=
      S.sub_mem (S.sub_mem (sq _ (A.add_mem hx hy)) (sq _ hx)) (sq _ hy)
    have f := S.smul_mem (2:K)⁻¹ e
    have dt : (2:D)≠0 := by
      intro h
      have e : algebraMap K D (2:K)=algebraMap K D 0 := by rw [map_ofNat,map_zero,h]
      exact h2 ((algebraMap K D).injective e)
    rw [Algebra.smul_def,map_inv₀,map_ofNat] at f
    have h : (2:D)⁻¹*((x+y)^2-x^2-y^2)=x*y := by
      field_simp
      ring
    exact h ▸ f

end ProductFlags.FieldGraph
