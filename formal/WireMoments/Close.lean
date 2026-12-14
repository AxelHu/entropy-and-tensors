import WireMoments.Contraction
import WireMoments.Level

/-! Summing two vertices of the pentagon imposes both arm equations. -/
namespace WireMoments
open Finset FourCopies
variable {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K] [Fintype K]
  [DecidableEq K] (χ : AddChar K ℂ) (faithful : ∀ x, χ x=1 ↔ x=0)
include faithful in
theorem mask (d : I → K) :
    ∑ u : I → K, χ (dot d u) = if d=0 then (Fintype.card (I → K):ℂ) else 0 := by
  classical
  let ψ : AddChar (I → K) ℂ :=
    ⟨fun u => χ (dot d u),by simp [dot],by
      intro a b
      simp only [dot,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]⟩
  have eq : ψ=0 ↔ d=0 := by
    constructor
    · intro h
      funext i
      have e : χ (dot d (fun j => if i=j then 1 else 0)) = 1 := by
        change ψ _ = 1
        rw [h]
        rfl
      simpa [dot,mul_ite] using (faithful _).mp e
    · intro h
      subst d
      ext u
      change χ (dot 0 u) = 1
      simp [dot]
  change ∑ u, ψ u = _
  rw [AddChar.sum_eq_ite,if_congr eq rfl rfl]

noncomputable def inner (T S R W : Equiv.Perm I) (z : Spin I K) :=
  ∑ u : I → K, ∑ w : I → K, χ (action T S R W z.1 z.2.1 u z.2.2 w)

include faithful in
theorem closed (T S R W : Equiv.Perm I) (x y v : I → K) :
    inner χ T S R W (x,y,v) =
      if arm R W x v = 0 ∧ arm (T.trans R) S y v = 0 then
        χ (fee T x y) * (Fintype.card (I → K):ℂ)^2 else 0 := by
  unfold inner
  simp only [incidence,AddChar.map_add_eq_mul,← mul_sum,← sum_mul,mask χ faithful]
  by_cases ex : arm R W x v = 0 <;> by_cases ey : arm (T.trans R) S y v = 0 <;>
    simp [ex,ey, pow_two,mul_assoc]

end WireMoments
