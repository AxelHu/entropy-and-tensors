import WireMoments.Boundary
import WireMoments.Chart

/-! Difference of two pentagon exponents. The five permutations
are the identity, T⁻¹, (TS)⁻¹, R and W⁻¹, in cyclic order. -/
namespace WireMoments
open Finset
variable {I K : Type*} [Fintype I] [CommRing K]

def pent (x y u v w : I → K) := ∑ i,
    (x i*y i + y i*u i + u i*v i + v i*w i + w i*x i)

def dot (d u : I → K) := ∑ i, d i * u i

def action (T S R W : Equiv.Perm I) (x y u v w : I → K) :=
  pent x y u v w -
  pent x (y ∘ T.symm) (u ∘ (S.trans T).symm) (v ∘ R) (w ∘ W.symm)

theorem orbit (T S R W : Equiv.Perm I) (x y u v w : I → K) :
    pent x (y ∘ T.symm) (u ∘ (S.trans T).symm) (v ∘ R) (w ∘ W.symm) =
      ∑ i, (x (T i)*y i + y (S i)*u i + u i*v (R (T (S i))) +
          v (R (W i))*w i + w i*x (W i)) := by
  simp only [pent, sum_add_distrib,Function.comp_apply]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · rw [← Equiv.sum_comp T (fun i => x i*y (T.symm i))]
          simp
        · rw [← Equiv.sum_comp (S.trans T) (fun i => y (T.symm i)*u ((S.trans T).symm i))]
          simp
      · rw [← Equiv.sum_comp (S.trans T) (fun i => u ((S.trans T).symm i)*v (R i))]
        simp
    · rw [← Equiv.sum_comp W (fun i => v (R i)*w (W.symm i))]
      simp
  · rw [← Equiv.sum_comp W (fun i => w (W.symm i)*x i)]
    simp

theorem incidence (T S R W : Equiv.Perm I) (x y u v w : I → K) :
    action T S R W x y u v w =
       fee T x y + dot (arm (T.trans R) S y v) u + dot (arm R W x v) w := by
  unfold action
  rw [orbit]
  unfold pent fee dot
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [arm,Equiv.trans_apply]
  ring

end WireMoments
