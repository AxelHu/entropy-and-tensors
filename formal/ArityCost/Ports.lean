import ArityCost.Rare
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Multilinearity of the integer sieve modulo a fixed prime power.
The input readings need only be additive up to a controlled error. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

structure Port (p a : ℕ) (I : Finset ι) (A : ι → ℕ) (X : Type) [AddCommGroup X] where
  read : X → ι → ℤ
  depth : ∀ x, ∀ j ∈ I, dv p (A j) (read x j)
  error : ∀ x y j, dv p (if j ∈ I then a-A j else a)
    (read (x+y) j - (read x j + read y j))

variable {I : Finset ι} {A : ι → ℕ} {X : Type} [AddCommGroup X]
    (P : σ → Port p a I A X)

omit [Fintype ι] in
lemma word_add (w : σ → ι) (x : σ → X) (s : σ) (u v : X) :
    let f := fun z => mask I w * ∏ r, (P r).read (update x s z r) (w r)
    dv p a (f (u+v) - (f u + f v)) := by
  let R := ∏ r ∈ univ.erase s, (P r).read (x r) (w r)
  have one (z : X) : ∏ r, (P r).read (update x s z r) (w r) =
      (P s).read z (w s) * R := by
    rw [←mul_prod_erase _ _ (mem_univ s), update_self]
    congr 1
    exact prod_congr rfl fun r hr => by rw [update_of_ne (mem_erase.mp hr).1]
  dsimp only
  rw [one,one,one,←mul_add,←mul_sub,←add_mul,←sub_mul]
  by_cases k : mask I w = 0
  · rw [k,zero_mul];exact dv.zero _ _
  apply dvd_mul_of_dvd_right
  have e := (P s).error u v (w s)
  split at e
  · rename_i h
    obtain ⟨r,hr,g⟩ := repeated k h
    have v₀ : dv p (A (w s)) R := by
      rw [←g]
      exact Dvd.dvd.trans ((P r).depth (x r) _ (g.symm ▸ h))
        (dvd_prod_of_mem (fun j => (P j).read (x j) (w j)) (mem_erase.mpr ⟨hr,mem_univ _⟩))
    exact (e.mul v₀).weaken (by omega)
  exact dvd_mul_of_dvd_left e _

def form : MultilinearMap ℤ (fun _ : σ => X) (Cyc p a) := by
  let f := fun x : σ → X => (value I (fun s => (P s).read (x s)) : Cyc p a)
  have h (x : σ → X) (s : σ) (u v : X) :
      f (update x s (u+v)) = f (update x s u) + f (update x s v) := by
    unfold f
    rw [← Int.cast_add,←sub_eq_zero,←Int.cast_sub,dv.cast]
    unfold value
    rw [←sum_add_distrib,←sum_sub_distrib]
    exact Finset.dvd_sum fun w _ => word_add P w x s u v
  refine MultilinearMap.mk' f h ?_
  intro x s c u
  exact map_zsmul (AddMonoidHom.mk' (fun z => f (update x s z)) (h x s)) c u

end
end ArityCost
