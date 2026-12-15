import NullWindow.Spaces
import Mathlib.Tactic.FinCases

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve

def anti (D : X →ₗ[K] X →ₗ[K] K) : Alt K X 2 := by
  refine AlternatingMap.mk (MultilinearMap.mk'
    (fun v : Fin 2 → X => D (v 0) (v 1) - D (v 1) (v 0)) ?_ ?_) ?_
  · intro v i x y
    fin_cases i <;> simp [map_add] <;> ring
  · intro v i c x
    fin_cases i <;> simp [map_smul] <;> ring
  · intro v i j he hn
    change D (v 0) (v 1) - D (v 1) (v 0) = 0
    have h : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rw [h,sub_self]

lemma anti_apply (D : X →ₗ[K] X →ₗ[K] K) (x y : X) :
    anti D ![x,y] = D x y - D y x := rfl

lemma ext2 {B C : Alt K X 2} (h : ∀ x y : X, B ![x,y] = C ![x,y]) : B = C := by
  apply AlternatingMap.ext
  intro v
  have hv : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  simpa only [hv] using h (v 0) (v 1)

lemma zero_left (B : Alt K X 2) (x : X) : B ![0,x] = 0 := by
  have h := B.curryLeft.map_zero
  have he := congrArg (fun A : Alt K X 1 => A ![x]) h
  exact he


end BilinearMoments
end
