import BilinearTails.Readout
import BilinearMoments.Family

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

/-- The columns may coincide or be dependent; they may not be zero.
The site hypothesis is an affine *lower* bound on every nonempty
subset rank. The coefficient D need not be invertible in the field. -/
theorem envelope [FiniteDimensional K X] [FiniteDimensional K V]
    (v : ι → X) (U : ι → Submodule K V) {a b D : ℕ} {S : Finset ι}
    (hv : ∀ i ∈ S, v i ≠ 0)
    (hu : ∀ J ⊆ S, J.Nonempty → a + b * #J ≤ D * finrank K (sumSites U J)) :
    a * finrank K (cols K v S) + b * #S ≤ D * finrank K (reading v U S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      have h0 : cols K v ∅ = ⊥ := by rw [cols,coe_empty,Set.image_empty,Submodule.span_empty]
      rw [h0];simp
    obtain ⟨J,hjs,hc,f,hf,hg⟩ := peel (K:=K) v h hv
    have ha := ih J hjs (fun i hi => hv i (hjs.1 hi))
      (fun A hA => hu A (hA.trans hjs.1))
    have hd : (S \ J).Nonempty := by
      obtain ⟨i,hi,hout⟩ := (ssubset_iff_of_subset hjs.1).mp hjs
      exact ⟨i,mem_sdiff.mpr ⟨hi,hout⟩⟩
    have hb := hu _ sdiff_subset hd
    have he := Nat.mul_le_mul_left D (grow v U f hjs.1 hf hg)
    have ht := Nat.mul_le_mul_left a hc
    have hj := congrArg (b * ·) (card_sdiff_add_card_eq_card hjs.1)
    dsimp only at hj
    rw [mul_add] at hj he
    rw [mul_add,mul_one] at ht
    omega

open BilinearMoments

/-- Linear equations for a relation constrained to a subspace on the index side. -/
def observe [Fintype ι] (v : ι → X) :
    (ι → V) →ₗ[K] (Dual K X →ₗ[K] V) :=
  ∑ i, (atColumn (v i)).comp (LinearMap.proj i)

lemma observe_eval [Fintype ι] (v : ι → X) (x : ι → V) :
    (observe (K:=K) v) x = ∑ i, atColumn (v i) (x i) := by
  rw [observe,LinearMap.sum_apply]
  rfl

lemma reading_cover [Fintype ι] (v : ι → X) (U : ι → Submodule K V) :
    reading v U univ ≤ (family U).map (observe v) := by
  refine iSup₂_le fun i _ => ?_
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨Pi.single i y,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j;rw [Pi.single_eq_same];exact hy
    rw [Pi.single_eq_of_ne hj]
    exact (U j).zero_mem
  rw [observe_eval,sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,map_zero]
  simp

theorem relation_bound [FiniteDimensional K X] [FiniteDimensional K V]
    [Fintype ι] (v : ι → X) (U : ι → Submodule K V) {a b D : ℕ}
    (hv : ∀ i, v i ≠ 0)
    (hu : ∀ J, J.Nonempty → a + b * #J ≤ D * finrank K (sumSites U J)) :
    D * finrank K ↥(family U ⊓ LinearMap.ker (observe v)) +
        (a * finrank K (cols K v univ) + b * Fintype.card ι) ≤ D * ∑ i, finrank K (U i) := by
  have hm := envelope (K:=K) v U (S:=univ) (fun i _ => hv i) (fun s _ => hu s)
  rw [card_univ] at hm
  have hc := FactorialThreshold.image_cost (observe v) (family U)
  rw [(fibEquiv U).finrank_eq, finrank_pi_fintype] at hc
  have hb := Nat.mul_le_mul_left D (Submodule.finrank_mono (reading_cover v U))
  rw [← hc,mul_add]
  omega

end BilinearTails
end
