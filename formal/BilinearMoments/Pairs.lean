import BilinearMoments.Alternator

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open ExteriorSieve

lemma shiftL (x y : V) : update ![0,x] 0 y = ![y,x] := by
  funext i; fin_cases i <;> simp

lemma shiftR (x y : V) : update ![x,0] 1 y = ![x,y] := by
  funext i; fin_cases i <;> simp

def bil (A : Alt K V 2) : V →ₗ[K] V →ₗ[K] K where
  toFun x := {
    toFun y := A ![x,y]
    map_add' y z := by simpa only [shiftR] using A.map_update_add ![x,0] 1 y z
    map_smul' a y := by simpa only [shiftR] using A.map_update_smul ![x,0] 1 a y }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simpa only [shiftL] using A.map_update_add ![0,z] 0 x y
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    simpa only [shiftL] using A.map_update_smul ![0,z] 0 a x

lemma reflect (A : Alt K V 2) (x y : V) : bil A x y = -bil A y x := by
  have h := A.map_swap ![y,x] (zero_ne_one : (0:Fin 2) ≠ 1)
  have he : ![y,x] ∘ Equiv.swap (0:Fin 2) 1 = ![x,y] := by
    funext i; fin_cases i <;> simp
  rw [he] at h
  exact h

lemma eval_pull (A : Alt K V 2) (L : X →ₗ[K] V) (x y : X) :
    bil (pull L 2 A) x y = bil A (L x) (L y) := by
  have he : L ∘ ![x,y] = ![L x,L y] := by funext i; fin_cases i <;> rfl
  change A (L ∘ ![x,y]) = _
  rw [he]
  rfl


end BilinearMoments
end
