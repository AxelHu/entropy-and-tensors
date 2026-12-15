import BilinearMoments.Alternator

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve

abbrev Stack (K X ι : Type) [Field K] [AddCommGroup X] [Module K X] :=
  ι → Alt K X 2

variable [Fintype ι]

def rows (S : V →ₗ[K] (ι → X)) : Stack K X ι →ₗ[K] (V → X → K) where
  toFun B v x := ∑ i, B i ![S v i,x]
  map_add' _ _ := by ext; simp [sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_sum]

def roof (S : V →ₗ[K] (ι → X)) := ⨆ i, LinearMap.range ((LinearMap.proj i).comp S)

omit [Fintype ι] in
lemma entry (S : V →ₗ[K] (ι → X)) (v : V) (i : ι) : S v i ∈ roof S :=
  (le_iSup (fun i => LinearMap.range ((LinearMap.proj i).comp S)) i) ⟨v,rfl⟩

omit [Fintype ι] in
lemma subroom [FiniteDimensional K V] [FiniteDimensional K X]
    (f : ι → V →ₗ[K] X) (s : Finset ι) :
    finrank K ↥(⨆ i ∈ s, LinearMap.range (f i)) ≤ s.card * finrank K V := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hl := (f a).finrank_range_add_finrank_ker
    have ht := (f a).range.finrank_sup_add_finrank_inf_eq (⨆ i ∈ s, LinearMap.range (f i))
    rw [Finset.iSup_insert,Finset.card_insert_of_notMem ha,add_mul,one_mul]
    omega

lemma span_cost [FiniteDimensional K V] [FiniteDimensional K X] (S : V →ₗ[K] (ι → X)) :
    finrank K (roof S) ≤ Fintype.card ι * finrank K V := by
  have he : (⨆ i ∈ univ, LinearMap.range ((LinearMap.proj i).comp S)) = roof S := by
    simp [roof]
  have h := subroom (fun i => (LinearMap.proj i).comp S) univ
  rw [he,card_univ] at h
  exact h

variable {Y : Type} [AddCommGroup Y] [Module K Y]

def pair (D : V →ₗ[K] Y →ₗ[K] K) (u : X →ₗ[K] V) (w : X →ₗ[K] Y) :
    X →ₗ[K] X →ₗ[K] K where
  toFun x := (D (u x)).comp w
  map_add' _ _ := by ext;simp
  map_smul' _ _ := by ext;simp

def stackLift (u : (ι → X) →ₗ[K] V) (w : X →ₗ[K] Y) :
    (V →ₗ[K] Y →ₗ[K] K) →ₗ[K] Stack K X ι where
  toFun D i := anti (pair D (u.comp (LinearMap.single K (fun _ => X) i)) w)
  map_add' D E := by
    funext i
    apply ext2
    intro x y
    simp only [anti_apply,Pi.add_apply,AlternatingMap.add_apply,pair,LinearMap.coe_mk,
      AddHom.coe_mk,LinearMap.comp_apply,LinearMap.add_apply]
    ring
  map_smul' a D := by
    funext i
    apply ext2
    intro x y
    simp [anti_apply,pair]
    ring


end BilinearMoments
end
