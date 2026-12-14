import QuotientBaer.Bridge

/-! Lifting one primitive functional from the germ. Only countably many
equations are spread out. The full annihilator need not be countable. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


namespace Stalk
open Finset
variable {ι : Type u} {p : m.IsPrime}

lemma patch_many {J : Type*} [Countable J] {x y : J → R}
    (d : RegularPowers R) (w : PPoint m)
    (h : ∀ i, q p (x i) = q p (y i)) :
    ∃ e, Off m e ∧ ∀ i, e*x i=e*y i := by
  choose s u v using fun i => eq_off d (h i)
  obtain ⟨f,g⟩ := ((Set.countable_range s).insert 1).exists_eq_range (Set.insert_nonempty _ _)
  obtain ⟨e,l,k⟩ := w f (fun n => by
    have a : f n ∈ insert 1 (Set.range s) := g.symm ▸ Set.mem_range_self _
    rcases a with a|⟨i,t⟩
    · rw [a];exact ⟨p.one_notMem,mul_one _⟩
    rw [←t];exact u i)
  refine ⟨e,l,fun i => ?_⟩
  obtain ⟨n,hn⟩ : s i ∈ Set.range f := g ▸ Set.mem_insert_of_mem _ (Set.mem_range_self i)
  have a : e*s i=e := by rw [mul_comm,←hn,k n]
  rw [←a,mul_assoc,v,mul_assoc]

variable [Fintype ι]
lemma spread_many (d : RegularPowers R) (w : PPoint m)
    {U : Submodule R (ι → R)} {J : Type*} [Countable J] {z : J → ι → R}
    (h : ∀ j, vec p (z j) ∈ U.map (vec p)) :
    ∃ e, Off m e ∧ ∀ j, e • z j ∈ U := by
  choose y u v using h
  let X (a : J × ι) := y a.1 a.2
  let Y (a : J × ι) := z a.1 a.2
  have hp (a) : q p (X a) = q p (Y a) := congrFun (v a.1) a.2
  obtain ⟨e,l,k⟩ := patch_many d w hp
  refine ⟨e,l,fun j => ?_⟩
  have b : e • y j = e • z j := funext fun i => k (j,i)
  rw [←b];exact U.smul_mem _ (u j)

lemma pivot (d : RegularPowers R) (p : m.IsPrime) (w : PPoint m)
    (h : Profile.Test (S p)) [Nonempty ι]
    (U : Submodule R (ι → R)) (u : CG U) :
    ∃ l : (ι → R) →ₗ[R] R, (∃ x, l x ∉ m) ∧
      ∀ x ∈ U, ∀ y : ι → R, l x • y ∈ U := by
  classical
  haveI : Nontrivial (S p) := ⟨1,0,nonunit p⟩
  obtain ⟨J,hJ,_⟩ := Ideal.exists_le_maximal (⊥ : Ideal (S p)) bot_ne_top
  obtain ⟨l,⟨z,_,nz⟩,k⟩ := Profile.primitive hJ.isPrime (h _ hJ)
    univ univ_nonempty (U.map (vec p)) (by simp [Supported])
  obtain ⟨x,rfl⟩ := onto_vec p z
  obtain ⟨L,j⟩ := form p l
  have a : L x ∉ m := fun nx => nz ((j x) ▸ over p d hJ.isPrime nx)
  obtain ⟨c,uc⟩ := u
  let g (r : ℕ × ι) := L (c r.1) • (Pi.single r.2 1 : ι → R)
  have hp (r) : vec p (g r) ∈ U.map (vec p) := by
    unfold g
    rw [map_smulₛₗ,j]
    apply k _ _ _ (by simp [Supported])
    apply Submodule.mem_map_of_mem
    rw [←uc]
    exact subset_span (Set.mem_range_self _)
  obtain ⟨e,t,v⟩ := spread_many d w hp
  refine ⟨e • L,⟨x,p.mul_notMem t.1 a⟩,fun y hy Z => ?_⟩
  have r (n : ℕ) : (e • L) (c n) • Z ∈ U := by
    have B : Z = ∑ i, Z i • (Pi.single i 1 : ι → R) := by
      funext i; simp [Finset.sum_apply,Pi.single_apply]
    rw [B,Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [smul_comm,LinearMap.smul_apply,smul_eq_mul,mul_smul]
    exact U.smul_mem _ (v (n,i))
  rw [←uc] at hy
  induction hy using Submodule.span_induction with
  | mem _ H => obtain ⟨n,rfl⟩ := H;exact r n
  | zero => simp
  | add u v _ _ b c => rw [map_add,add_smul];exact U.add_mem b c
  | smul s y _ b =>
    rw [map_smul,smul_eq_mul,mul_smul];exact U.smul_mem _ b

end Stalk
end
end QuotientBaer
