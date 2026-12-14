import CountableCorner.Extend

/-! Countably presented modules over the regular part are cyclically separable. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

variable {A : Type u} [AddCommGroup A] [Module R A] {x : A}

lemma CP.cg (p : CP R A) : CG (⊤ : Submodule R A) := by
  obtain ⟨π,s,_⟩ := p
  have g := (seq_cg R).map π
  rwa [Submodule.map_top,LinearMap.range_eq_top.mpr s] at g

namespace RegularOn
variable (h : RegularOn e) (k : Paste R)
include h k

lemma retract (p : CP R A) (ex : e • x = x) :
    ∃ L : A →ₗ[R] A, L x = x ∧ ∀ y, L y ∈ R ∙ x := by
  obtain ⟨c,hc⟩ := p.cg
  let B := {φ : A →ₗ.[R] (R ∙ x) // CG φ.domain}
  let base : B := ⟨⟨R ∙ x,LinearMap.id⟩,cg_cyclic _⟩
  have exstep (n : ℕ) (φ : B) : ∃ ψ : B, φ.val ≤ ψ.val ∧ c n ∈ ψ.val.domain := by
    obtain ⟨ψ,hψ,d,u⟩ := h.extend k ex p φ.val φ.property (c n)
    exact ⟨⟨ψ,d⟩,hψ,u⟩
  choose step hs using exstep
  let b : ℕ → B := Nat.rec base step
  let T := fun n => (b n).val
  have mt : Monotone T := monotone_nat_of_le_succ fun n => (hs n (b n)).1
  have q : DirectedOn (· ≤ ·) (Set.range T) := mt.directed_le.directedOn_range
  let L := LinearPMap.sSup (Set.range T) q
  have u (n : ℕ) : T n ≤ L := LinearPMap.le_sSup q (Set.mem_range_self n)
  have top : L.domain = ⊤ := by
    apply eq_top_iff.mpr
    rw [←hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact (u (n+1)).1 (hs n (b n)).2
  let id : A →ₗ[R] L.domain := LinearMap.id.codRestrict L.domain fun y => by rw [top];trivial
  let r := L.toFun.comp id
  refine ⟨(R ∙ x).subtype.comp r,?_,fun y => (r y).property⟩
  let a : (T 0).domain := ⟨x,mem_span_singleton_self x⟩
  exact congrArg Subtype.val (LinearPMap.apply_comp_inclusion (u 0) a).symm

end RegularOn
end
end CountableCorner
