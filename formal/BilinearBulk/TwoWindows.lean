import BilinearBulk.Blocks

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [FiniteDimensional K V] [FiniteDimensional K X]

lemma window_cost {a b c d e f g s : ℕ} (ha : a+b=c) (hb : a ≤ d)
    (he : e + f = b) (h : e ≤ g) (q : 2*f+s ≤ s*s) :
    2*c+s ≤ 2*(d+g)+s^2 := by rw [sq]; omega

/-- Cost of suppressing a small probe on one component, and using the
resulting restrictions on a second, injective component. -/
theorem windows (f g : X →ₗ[K] Bi K V) (P D : Submodule K V)
    (L : Submodule K (Dual K V)) (hin : Injective g) (ha : ∀ x, ZeroDiag (g x))
    (hc : ∀ x, (∀ y ∈ P, f x y = 0) → ∀ y ∈ D, g x y ∈ L) :
    2 * finrank K X + (finrank K V - finrank K D) ≤
      2 * (finrank K P * finrank K V + finrank K D * finrank K L) +
      (finrank K V - finrank K D)^2 := by
  let R : X →ₗ[K] (P →ₗ[K] Dual K V) := (restrictRows P).comp f
  let T := LinearMap.ker R
  let U : X →ₗ[K] (D →ₗ[K] Dual K V) := (restrictRows D).comp g
  let W := T ⊓ LinearMap.ker U
  have a := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=X) (V₂:=P →ₗ[K] Dual K V) R
  have b := (LinearMap.range R).finrank_le
  rw [Module.finrank_linearMap,Subspace.dual_finrank_eq] at b
  have e := FactorialThreshold.image_cost (K:=K) (V:=X) (W:=D →ₗ[K] Dual K V) U T
  have h := cut (T.map U) ⊥ L (by
    rintro _ ⟨x,hx,rfl⟩ y
    apply hc x _ y y.2
    intro z hz
    exact DFunLike.congr_fun (show R x = 0 from hx) ⟨z,hz⟩)
    (by intro F _ z hz;rw [show z = 0 from hz,map_zero])
  rw [finrank_bot,Nat.sub_zero] at h
  have q := support_cap (W.map g) D.dualAnnihilator
    (by rintro _ ⟨x,_,rfl⟩;exact ha x)
    (by
      rintro _ ⟨x,hx,rfl⟩ y
      rw [Submodule.mem_dualAnnihilator]
      intro z hz
      have h : g x z = 0 := DFunLike.congr_fun (show U x = 0 from hx.2) ⟨z,hz⟩
      rw [skew (ha x),h];simp)
  have eq := FactorialThreshold.image_cost (K:=K) (V:=X) (W:=Bi K V) g W
  have eg : LinearMap.ker g = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    exact hin ((show g x = 0 from hx).trans (map_zero g).symm)
  rw [eg,inf_bot_eq,finrank_bot,add_zero] at eq
  have m : finrank K D.dualAnnihilator = finrank K V - finrank K D := by
    have t := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    omega
  rw [m,eq] at q
  change finrank K (LinearMap.range R) + finrank K T = _ at a
  change finrank K (T.map U) + finrank K W = _ at e
  exact window_cost a b e h q


end BilinearBulk
end
