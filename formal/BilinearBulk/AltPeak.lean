import BilinearBulk.RectPeak
import BilinearBulk.Schur

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

def readCross (P : Submodule K V) : Bi K V →ₗ[K] (V →ₗ[K] Dual K P) where
  toFun C := crossRead P C
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional K V] [FiniteDimensional K X] [Fintype ι]

/-- Alternating matrix spaces tied together by injective projections admit
one common dimension bound in terms of the largest *sum* of ranks. -/
theorem simultaneous (f : ι → X →ₗ[K] Bi K V)
    (hin : ∀ i, Injective (f i)) (ha : ∀ i x, ZeroDiag (f i x))
    (hm : ∀ y, (∑ i, rk (f i y)) ≤ r) :
    2*Fintype.card ι*finrank K X ≤
      finrank K V*r + 4*Fintype.card ι*(Fintype.card ι * (r*r)) := by
  obtain ⟨x,hx⟩ := bounded_peak _ hm
  choose P hP using fun i => (LinearMap.ker (f i x)).exists_isCompl
  have eq (i : ι) : rk (f i x) = finrank K (P i) :=
    (complement_dim _ _ (hP i)).symm
  have sm (i : ι) : finrank K (P i) ≤ r := by
    rw [← eq]
    exact (single_le_sum (f:=fun j => rk (f j x)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (hm x)
  have hf (i : ι) : full (f i x) (P i) := compl_full (hP i) (ha i x)
  let g := fun i => (pull (P i).subtype).comp (f i)
  let T := LinearMap.ker (LinearMap.pi g)
  have hz (y : T) (i : ι) : pull (P i).subtype (f i y.val) = 0 :=
    congrFun (show LinearMap.pi g y.val = 0 from y.2) i
  have hh (y : T) (i : ι) : rk (f i x+f i y.val) = finrank K (P i) := by
    have he : ∀ j, rk (f j x) ≤ rk (f j (x+y.val)) := by
      intro j
      rw [eq,map_add]
      exact ((hf j).add (hz y j)).rank
    rw [← map_add,← all_tied he (hx (x+y.val)) i,eq]
  let h := fun i => ((readCross (P i)).comp (f i)).comp T.subtype
  have hi (i : ι) : Injective (h i) := by
    refine zero_check (K:=K) (X:=T) (W:=V →ₗ[K] Dual K (P i)) (h i) ?_
    intro y hy
    apply Subtype.ext
    apply hin i
    change f i y.val = f i 0
    rw [map_zero]
    exact squeeze (hf i) (eq i) (ha i _) (hh y i) hy
  have he := rect_peak (r:=r) h hi (by
    intro i; rw [Subspace.dual_finrank_eq]; exact sm i) (by
      intro y;rw [Finset.mul_sum]
      exact (sum_le_sum (fun i _ => half (ha i _) (hz y i))).trans (hm y.val))
  have hb : finrank K X ≤ Fintype.card ι * (r*r) + finrank K T := by
    apply bundle g
    intro i
    unfold Bi
    rw [Module.finrank_linearMap,Module.finrank_linearMap,finrank_self,mul_one]
    exact Nat.mul_le_mul (sm i) (sm i)
  nlinarith only [he,Nat.mul_le_mul_left (2*Fintype.card ι) hb]


end BilinearBulk
end
