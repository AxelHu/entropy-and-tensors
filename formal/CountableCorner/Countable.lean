import CountableCorner.Size
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Presentations indexed by naturals. -/
namespace CountableCorner
open Cardinal Submodule
noncomputable section
universe u
variable {R X A : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A]

abbrev Seq (R : Type*) [Zero R] := ℕ →₀ R

def CG (U : Submodule R X) := ∃ c : ℕ → X, span R (Set.range c) = U

def CP (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :=
  ∃ π : Seq R →ₗ[R] A, Function.Surjective π ∧ CG π.ker

lemma cg_span {S : Set X} (h : S.Countable) : CG (span R S) := by
  obtain ⟨c,k⟩ := (h.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  exact ⟨c,by rw [←k,span_insert_zero]⟩

lemma cg_size {U : Submodule R X} (h : Size U ℵ₀) : CG U := by
  obtain ⟨s,m,rfl⟩ := h
  exact cg_span (Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp m))

lemma CG.sup {U V : Submodule R X} (u : CG U) (v : CG V) : CG (U ⊔ V) := by
  obtain ⟨c,rfl⟩ := u
  obtain ⟨d,rfl⟩ := v
  rw [←span_union]
  exact cg_span ((Set.countable_range _).union (Set.countable_range _))

lemma CG.map {U : Submodule R X} (u : CG U) (f : X →ₗ[R] A) : CG (U.map f) := by
  obtain ⟨c,rfl⟩ := u
  rw [map_span]
  exact cg_span ((Set.countable_range _).image _)

lemma CG.cover (u : CG (⊤ : Submodule R X)) :
    ∃ g : Seq R →ₗ[R] X, Function.Surjective g := by
  obtain ⟨c,t⟩ := u
  exact ⟨Finsupp.linearCombination R c,LinearMap.range_eq_top.mp
    (by rw [Finsupp.range_linearCombination,t])⟩

lemma seq_cg (R : Type*) [CommRing R] : CG (⊤ : Submodule R (Seq R)) :=
  cg_size (free_size _)

lemma present [Module.Projective R X] (u : CG (⊤ : Submodule R X))
    (f : X →ₗ[R] A) (s : Function.Surjective f) (v : CG f.ker) : CP R A := by
  obtain ⟨g,hg⟩ := u.cover
  obtain ⟨h,l⟩ := Module.projective_lifting_property g (LinearMap.id (R := R) (M := X)) hg
  let E : Seq R →ₗ[R] Seq R := LinearMap.id - h.comp g
  have z (x : X) : g (h x) = x := DFunLike.congr_fun l x
  refine ⟨f.comp g,s.comp hg,?_⟩
  have k : (f.comp g).ker = (⊤ : Submodule R (Seq R)).map E ⊔ f.ker.map h := by
    ext x
    rw [Submodule.mem_sup]
    constructor
    · intro hx
      exact ⟨E x,⟨x,trivial,rfl⟩,h (g x),⟨g x,hx,rfl⟩,sub_add_cancel _ _⟩
    rintro ⟨_,⟨y,_,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
    change f (g ((y-h (g y))+h w)) = 0
    rw [map_add,map_sub,z,z,sub_self,zero_add]
    exact hw
  rw [k]
  exact ((seq_cg _).map E).sup (v.map h)

lemma cp_quotient [Module.Free R X] (u : Size (⊤ : Submodule R X) ℵ₀)
    (U : Submodule R X) (k : Size U ℵ₀) : CP R (X ⧸ U) :=
  present (cg_size u) U.mkQ U.mkQ_surjective (by rw [ker_mkQ];exact cg_size k)

end
end CountableCorner
