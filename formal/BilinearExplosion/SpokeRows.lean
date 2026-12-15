import BilinearExplosion.Spoke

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
include hpeak in
lemma peak_test (hC : C ∈ A) (hx : B x = 0)
    (hk : ∀ z, (B+C) z = 0 → B z = 0) : (B+C) x = 0 := by
  have ht : LinearMap.ker (B+C) ≤ LinearMap.ker B := fun z hz => hk z hz
  have he : LinearMap.ker (B+C) = LinearMap.ker B := by
    apply Submodule.eq_of_le_of_finrank_le ht
    have ha := hpeak C hC
    have := B.finrank_range_add_finrank_ker
    have := (B+C).finrank_range_add_finrank_ker
    unfold rk at ha
    omega
  exact LinearMap.mem_ker.mp (he.symm ▸ (LinearMap.mem_ker.mpr hx) : x ∈ LinearMap.ker (B+C))

include hA hB hpeak in
lemma spoke_row (hC : C ∈ spoke A p) (hx : B x = 0) (hp : p x = 1) :
    C x ∈ LinearMap.range B := by
  have ha := hA C hC.1
  by_contra hn
  have hm : (B+C) x = 0 := by
    apply peak_test hpeak hC.1 hx
    intro z hz
    have hl : C x z = 0 := by
      have h := congrArg (fun f : Dual K V => f x) hz
      change B z x + C z x = 0 at h
      rw [skew hB z x,skew ha z x,hx] at h
      simpa using h
    have he : C z = p z • C x := by
      apply LinearMap.ext
      intro w
      rw [spoke_eval hp ha hC,hl,mul_zero,sub_zero]
      rfl
    have hw : p z = 0 := by
      by_contra h
      apply hn
      refine ⟨(-p z)⁻¹ • z,?_⟩
      have he' : B z = - C z := eq_neg_of_add_eq_zero_left (show B z + C z = 0 from hz)
      rw [map_smul,he',he,
          ← neg_smul (p z) (C x),inv_smul_smul₀ (neg_ne_zero.mpr h)]
    rw [LinearMap.add_apply,he,hw,zero_smul,add_zero] at hz
    exact hz
  rw [LinearMap.add_apply,hx,zero_add] at hm
  exact hn (hm.symm ▸ (LinearMap.range B).zero_mem)


end BilinearExplosion
end
