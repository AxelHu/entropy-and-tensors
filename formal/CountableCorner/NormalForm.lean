import CountableCorner.Uniform
import CountableCorner.Retract

/-! A diagonal presentation up to germ equality. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

lemma Axis.normal (h : Axis m p) (q : thin m A) (cg : CG (⊤ : Submodule R A)) :
    ∃ b : Seq R →ₗ[R] A, Function.Surjective b ∧
      ∃ n : ℕ → ℕ, CountableCorner.powers p n ≤ b.ker ∧ ∀ x ∈ b.ker, ∃ s ∉ m, s • x ∈ CountableCorner.powers p n := by
  obtain ⟨S,d,g⟩ := decomposition h q
  obtain ⟨v,t⟩ := enumerate cg d g
  choose n a w using fun i => h.length q (v i)
  refine ⟨Finsupp.linearCombination R v,?_,n,?_,?_⟩
  · intro y
    have l := t.covers y
    rw [one_smul,←Finsupp.range_linearCombination] at l
    exact l
  · intro x hx
    rw [LinearMap.mem_ker,Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨b,e⟩ := hx i
    rw [e,mul_comm,mul_smul,a,smul_zero]
  exact fun x hx => clears h.prime fun i => w i _ (t.separates x hx i)

lemma germ_diagonal (h : Axis m p) (pA : CP R A) :
    ∃ (π : Seq R →ₗ[R] A) (D C : Seq R →ₗ[R] Seq R) (n : ℕ → ℕ),
      Function.Surjective π ∧ CG π.ker ∧
      (∀ x ∈ CountableCorner.powers p n, π (D x) ∈ vanished m h.prime A) ∧
      (∀ x, π (D (C x) - x) ∈ vanished m h.prime A) ∧
      (∀ x ∈ π.ker, ∃ s ∉ m, s • C x ∈ CountableCorner.powers p n) ∧
      ∀ x, ∃ s ∉ m, s • (C (D x) - x) ∈ CountableCorner.powers p n := by
  let M := vanished m h.prime A
  let g := M.mkQ
  have sg : Function.Surjective g := M.mkQ_surjective
  have cg := pA.cg.map g
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr sg] at cg
  obtain ⟨b,hb,n,l,t⟩ := h.normal (thin_germ m h.prime A) cg
  obtain ⟨π,u,k⟩ := pA
  letI := Module.Free.of_basis (Finsupp.basisSingleOne : Module.Basis ℕ R (Seq R))
  obtain ⟨D,d⟩ := Module.projective_lifting_property (g.comp π) b (sg.comp u)
  obtain ⟨C,c⟩ := Module.projective_lifting_property b (g.comp π) hb
  have eq (x) : g (π (D x)) = b x := DFunLike.congr_fun d x
  have ec (x) : b (C x) = g (π x) := DFunLike.congr_fun c x
  have z (a) : a ∈ vanished m h.prime A ↔ g a = 0 :=
    (Submodule.Quotient.mk_eq_zero M).symm
  refine ⟨π,D,C,n,u,k,?_,?_,?_,?_⟩
  · intro x hx
    rw [z,eq]
    exact l hx
  · intro x;rw [z,map_sub,map_sub,eq,ec,sub_self]
  · intro x hx
    apply t
    rw [LinearMap.mem_ker,ec,show π x = 0 from hx,map_zero]
  intro x
  apply t
  rw [LinearMap.mem_ker,map_sub,ec,eq,sub_self]

end
end CountableCorner
