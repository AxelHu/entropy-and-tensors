import LayerCriterion.Local
import Mathlib.Tactic.LinearCombination

/-! The two-generator obstruction, symmetric in its two tensor factors. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

namespace Jordan
variable (a b : R)

def block : Submodule R (R × R) := Submodule.span R {(a,0),(b,a)}

lemma finite :
    Module.FinitePresentation R ((R × R) ⧸ block a b) :=
  Module.finitePresentation_of_surjective _ (block a b).mkQ_surjective (by
    rw [ker_mkQ];exact fg_def.mpr ⟨_, Set.toFinite _,rfl⟩)

lemma column {x : R × R} (h : x ∈ block a b) :
    ∃ u v, x.1 = u*a+v*b ∧ x.2 = v*a := by
  rw [block,mem_span_insert] at h
  obtain ⟨u,y,hy,rfl⟩ := h
  obtain ⟨v,rfl⟩ := mem_span_singleton.mp hy
  exact ⟨u,v,rfl,by simp⟩

def detector (m : Ideal R) : Ideal R where
  carrier := {x | ∃ u v : R, v ∈ m ∧ x = u*a + v*b}
  zero_mem' := ⟨0,0,m.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨u,v,hv,rfl⟩ ⟨w,t,ht,rfl⟩
    exact ⟨u+w,v+t,m.add_mem hv ht,by ring⟩
  smul_mem' := by
    rintro r x ⟨u,v,hv,rfl⟩
    exact ⟨r*u,r*v,m.mul_mem_left _ hv,by simp only [smul_eq_mul];ring⟩

variable {a b}
def Incomparable (m : Ideal R) (a b : R) : Prop :=
  (∀ s : R, a ∣ s*b → s ∈ m) ∧ (∀ s : R, b ∣ s*a → s ∈ m)

lemma obstruction (hm : m.IsPrime) (h : Incomparable m a b) : b ∉ detector a b m := by
  rintro ⟨u,v,hv,e⟩
  have u' := h.1 (1-v) ⟨u, by linear_combination e⟩
  exact hm.one_notMem (by simpa using m.add_mem u' hv)

lemma local_test (hm : m.IsPrime) (h : Incomparable m a b) (r : R) (x y : R × R)
    (hx : r • x ∈ block a b) (hy : r • y ∈ block a b) :
    r * (x.1 * y.1) ∈ detector a b m := by
  obtain ⟨u,v,hx₁,hx₂⟩ := column a b hx
  obtain ⟨w,t,hy₁,_⟩ := column a b hy
  change r*x.1 = u*a+v*b at hx₁
  change r*x.2 = v*a at hx₂
  change r*y.1 = w*a+t*b at hy₁
  by_cases n : x.1 ∈ m
  · exact ⟨x.1*w,x.1*t,m.mul_mem_right _ n,by linear_combination x.1 * hy₁⟩
  by_cases e : v ∈ m
  · exact ⟨y.1*u,y.1*v,m.mul_mem_left _ e,by linear_combination y.1 * hx₁⟩
  have v₂ := h.1 (v*x.2)
    ⟨v*x.1-u*x.2, by linear_combination x.1 * hx₂ - x.2 * hx₁⟩
  have n₂ := (hm.mem_or_mem v₂).resolve_left e
  have z := h.2 (v*x.1-u*x.2)
    ⟨v*x.2, by linear_combination x.2 * hx₁ - x.1 * hx₂⟩
  exact (hm.mul_notMem e n (by simpa using m.add_mem z (m.mul_mem_left u n₂))).elim

end Jordan

end
end LayerCriterion
