import LayerCriterion.Patch

/-! Finitely many linearity equations can be imposed in a finitely presented
module mapping back to the original input. -/
namespace LayerCriterion.Approx
open Submodule Finset
noncomputable section
variable {R X A : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A]

abbrev Sample (R X : Type*) := Finset (R × X × X)

variable (s : Sample R X)

open Classical in
def labels : Finset X :=
  s.image (fun z => z.2.1) ∪ s.image (fun z => z.2.2) ∪
  s.image (fun z => z.2.1 + z.2.2) ∪ s.image (fun z => z.1 • z.2.1)

abbrev FreeLabel := ↥(labels s) → R

def base : FreeLabel s →ₗ[R] X := Fintype.linearCombination R (fun i => i.val)

open Classical in
def tag (x : X) : FreeLabel s :=
  if h : x ∈ labels s then Pi.single (⟨x,h⟩ : ↥(labels s)) 1 else 0

lemma eval {x : X} (h : x ∈ labels s) : base s (tag s x) = x := by
  classical
  simp [base,tag,h,Fintype.linearCombination_apply,Pi.single_apply]

def relations : Submodule R (FreeLabel s) :=
  span R ((fun z : R × X × X => tag s (z.2.1 + z.2.2) -
    (tag s z.2.1 + tag s z.2.2)) '' (s : Set (R × X × X))) ⊔
  span R ((fun z : R × X × X => tag s (z.1 • z.2.1) -
    z.1 • tag s z.2.1) '' (s : Set (R × X × X)))

lemma rel_kernel : relations s ≤ (base s).ker := by
  classical
  have p (z : R × X × X) (h : z ∈ s) :
      z.2.1 ∈ labels s ∧ z.2.2 ∈ labels s ∧ z.2.1 + z.2.2 ∈ labels s ∧
      z.1 • z.2.1 ∈ labels s :=
    ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h))),
     mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h))),
     mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h)),
     mem_union_right _ (mem_image_of_mem _ h)⟩
  apply sup_le <;> apply Submodule.span_le.mpr
  · rintro _ ⟨z,h,rfl⟩
    obtain ⟨a,b,c,_⟩ := p z h
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_add,eval _ a,eval _ b,eval _ c,sub_self]
  · rintro _ ⟨z,h,rfl⟩
    obtain ⟨a,_,_,d⟩ := p z h
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_smul,eval _ a,eval _ d,sub_self]

abbrev Model := FreeLabel s ⧸ relations s

def embed (x : X) : Model s := (relations s).mkQ (tag s x)

def back : Model s →ₗ[R] X := (relations s).liftQ (base s) (rel_kernel s)

lemma finite : Module.FinitePresentation R (Model s) := by
  apply Module.finitePresentation_of_surjective _ (relations s).mkQ_surjective
  rw [ker_mkQ]
  exact (fg_span (s.finite_toSet.image _)).sup (fg_span (s.finite_toSet.image _))

end
end LayerCriterion.Approx
