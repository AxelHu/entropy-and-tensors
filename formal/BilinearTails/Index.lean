import BilinearTails.Envelope

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearMoments
variable [Fintype ι] (P : Submodule K (ι → K)) (U : ι → Submodule K V)

abbrev symbol (i : ι) := P.mkQ ((Pi.basisFun K ι) i)

lemma symbol_span : cols K (symbol P) univ = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := P.mkQ_surjective z
  let e := Pi.basisFun K ι
  rw [← e.sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (into_cols (v':=symbol P) (mem_univ i))

lemma symbol_rank : finrank K (cols K (symbol P) univ) + finrank K P = Fintype.card ι := by
  rw [symbol_span,finrank_top,Submodule.finrank_quotient_add_finrank,finrank_pi]

lemma symbol_ne (he : ∀ x ∈ P, ∑ i, x i = 0) (i : ι) : symbol P i ≠ 0 := by
  rw [symbol,Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
  intro h
  have h' := he _ h
  simp [Pi.basisFun_apply,Pi.single_apply] at h'

lemma test (x : ι → V) (g : Dual K V) (f : Dual K ((ι → K) ⧸ P)) :
    g (observe (symbol P) x f) = f (P.mkQ (fun i => g (x i))) := by
  rw [observe_eval,LinearMap.sum_apply,map_sum]
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (fun i => g (x i)),map_sum,map_sum]
  simp only [column_apply, map_smul,Pi.basisFun_repr,symbol,smul_eq_mul,mul_comm]

lemma zero_of_dual (x : V) (h : ∀ f : Dual K V, f x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨f,hf,_⟩ := Submodule.exists_le_ker_of_notMem
    (show x ∉ (⊥ : Submodule K V) from hn)
  exact hf (h f)

abbrev indexed := family U ⊓ LinearMap.ker (observe (symbol P))

theorem mem_indexed (x : ι → V) :
    x ∈ indexed P U ↔ (∀ i, x i ∈ U i) ∧ ∀ g : Dual K V, (fun i => g (x i)) ∈ P := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro hx g
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply]
    apply zero_of_dual (K:=K)
    intro f
    rw [← test, show observe (symbol P) x = 0 from hx]
    simp
  intro hx
  apply LinearMap.ext
  intro f
  apply zero_of_dual (K:=K)
  intro g
  rw [test,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero P).mpr (hx g),map_zero]

/-- Every index-side subspace P satisfies the same slope bound.
For D = (#sites - 1), b = full span dimension minus r, use
a = D r - b - e, where e is the loss in the subset lower bounds. -/
theorem balanced [FiniteDimensional K V] {a b D e : ℕ}
    (he : ∀ x ∈ P, ∑ i, x i = 0) (hr : ∀ i, finrank K (U i) = r)
    (ha : a + b + e = D*r)
    (hu : ∀ J, J.Nonempty → a + b * #J ≤ D * finrank K (sumSites U J)) :
    D * finrank K (indexed P U) ≤ a * finrank K P + e * Fintype.card ι := by
  have h := relation_bound (symbol P) U (symbol_ne P he) hu
  simp_rw [hr] at h
  rw [sum_const,card_univ,smul_eq_mul,mul_left_comm,← ha,mul_comm (Fintype.card ι),
    add_mul,add_mul] at h
  have hz := congrArg (a * ·) (symbol_rank P)
  dsimp only at hz
  rw [mul_add] at hz
  unfold indexed
  omega

end BilinearTails
end
