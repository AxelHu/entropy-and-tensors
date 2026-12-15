import BilinearExplosion.SpokeRows

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable {A : Submodule K (Bi K V)} {B C D : Bi K V} {p q' : Dual K V} {x y : V}
  (hA : ∀ C ∈ A, ZeroDiag C) (hB : ZeroDiag B)
  (hpeak : ∀ C ∈ A, rk (B + C) ≤ rk B)

variable [FiniteDimensional K V]

include hA hB hpeak in
lemma spoke_cross (hC : C ∈ spoke A p) (hD : D ∈ spoke A q')
    (hx : B x = 0) (hy : B y = 0) (hp : p x = 1) (hq : q' y = 1)
    (hpx : p y = 0) (hqx : q' x = 0) {u : V} (hu : B u = C x) :
    D y u = 0 := by
  obtain ⟨v,hv⟩ := spoke_row hA hB hpeak hD hy hq
  have h1 := hA C hC.1
  have h2 := hA D hD.1
  have hg : D y x = 0 := by rw [←hv,skew hB v x,hx]; simp
  have hf : C x y = 0 := by rw [←hu,skew hB u y,hy]; simp
  have he : (C+D) x = C x := by
    ext w
    change C x w + D x w = _
    rw [spoke_eval hq h2 hD,hqx,hg]
    ring
  by_contra h
  have hv' : C x v ≠ 0 := by rw [←hu,skew hB u v,hv]; exact neg_ne_zero.mpr h
  have hkill : (B+(C+D)) x = 0 := by
    apply peak_test hpeak (A.add_mem hC.1 hD.1) hx
    intro z hz
    have hz' (w : V) : B z w + (C z w + D z w) = 0 :=
      congrArg (fun f : Dual K V => f w) hz
    have hxz : C x z = 0 := by
      have e := hz' x
      rw [skew hB z x,hx,skew h1 z x,skew h2 z x] at e
      have hd : D x z = 0 := by rw [spoke_eval hq h2 hD,hqx,hg];ring
      rw [hd] at e
      simpa using e
    have hyz : D y z = 0 := by
      have e := hz' y
      rw [skew hB z y,hy,skew h1 z y,skew h2 z y] at e
      have hc : C y z = 0 := by rw [spoke_eval hp h1 hC,hpx,hf];ring
      rw [hc] at e
      simpa using e
    have hrow (w : V) :
        B z w + (p z * C x w + q' z * D y w) = 0 := by
      have e := hz' w
      rw [spoke_eval hp h1 hC,spoke_eval hq h2 hD,hxz,hyz,mul_zero,mul_zero,
        sub_zero,sub_zero] at e
      exact e
    have hqz : q' z = 0 := by
      have e := hrow u
      rw [skew hB z u,hu,hxz,←hu,hB u,mul_zero,zero_add,neg_zero,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_right h
    have hpz : p z = 0 := by
      have e := hrow v
      rw [skew hB z v,hv,hyz,hqz,zero_mul,add_zero,neg_zero,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_right hv'
    ext w
    simpa [hpz,hqz] using hrow w
  rw [LinearMap.add_apply,hx,he,zero_add] at hkill
  exact hv' (by rw [hkill];rfl)


end BilinearExplosion
end
