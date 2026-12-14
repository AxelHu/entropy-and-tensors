import SliceDescent.Regular

/-! Exact homogeneous strength for cubics via a common linear zero space.
A quadratic here is a bilinear map evaluated on the diagonal. In
particular this formulation works without dividing by two or three.
We use function identities; over an infinite field these are polynomial
identities. The lower bound below even excludes function identities. -/
namespace SliceDescent.Cubic
open Finset Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {R : Type*} [Fintype R]

def HasStrength (f : V → K) (R : Type*) [Fintype R] : Prop :=
  ∃ (A : V →ₗ[K] (R → K)) (q : R → V →ₗ[K] Dual K V),
    ∀ x, f x = ∑ j, A x j * q j x x

lemma HasStrength.vanish {f : V → K} (h : HasStrength f R) :
    ∃ A : V →ₗ[K] (R → K), ∀ x, A x = 0 → f x = 0 := by
  obtain ⟨A,q,hq⟩ := h
  exact ⟨A,fun x hx => by simp [hq,hx]⟩

abbrev Tri (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] Dual K V

omit [Fintype R] in
lemma section_for_range (A : V →ₗ[K] (R → K)) :
    ∃ B : (R → K) →ₗ[K] V, ∀ x, A (B (A x)) = A x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective A.range.subtype
    (LinearMap.ker_eq_bot.mpr A.range.injective_subtype)
  obtain ⟨h,hh⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    (LinearMap.range_rangeRestrict A)
  refine ⟨h.comp g,?_⟩
  intro x
  have hg' : g (A x) = A.rangeRestrict x := LinearMap.congr_fun hg (A.rangeRestrict x)
  rw [LinearMap.comp_apply,hg']
  exact congrArg Subtype.val (LinearMap.congr_fun hh (A.rangeRestrict x))

theorem of_vanish (t : Tri K V) (A : V →ₗ[K] (R → K)) (h : ∀ x, A x = 0 → t x x x = 0) :
    HasStrength (fun x => t x x x) R := by
  classical
  obtain ⟨B,hB⟩ := section_for_range A
  let P := (LinearMap.id : V →ₗ[K] V) - B.comp A
  let e := fun j => B (Pi.basisFun K R j)
  let eval (v : V) : Dual K V →ₗ[K] K := (Module.Dual.eval K V) v
  have eval_eq (v : V) (φ : Dual K V) : eval v φ = φ v := rfl
  let q (j : R) : V →ₗ[K] Dual K V :=
    t (e j) + (t.flip (e j)).comp P + (((t.compr₂ (eval (e j))).comp P).compl₂ P)
  refine ⟨A,q,?_⟩
  intro x
  have hw : ∑ j, A x j • e j = x - P x := by
    have hrep := congrArg B ((Pi.basisFun K R).sum_repr (A x))
    simpa [P,e,map_sum] using hrep
  have hx := h (P x) (by simp [P,hB])
  have h1 := congrArg (fun v => t v x x) hw
  have h2 := congrArg (fun v => t (P x) v x) hw
  have h3 := congrArg (fun v => t (P x) (P x) v) hw
  simp only [map_sum,map_smul,map_sub,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,smul_eq_mul] at h1 h2 h3
  simp only [q,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.flip_apply,
    LinearMap.compr₂_apply, LinearMap.compl₂_apply,eval_eq,
    mul_add,sum_add_distrib]
  rw [h1,h2,h3,hx]
  abel

end
end SliceDescent.Cubic
