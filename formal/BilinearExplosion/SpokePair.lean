import BilinearExplosion.SpokeCross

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

include hA in
lemma test_full (hx : p x = 1) : finrank K ((spoke A p).map (test x)) =
    finrank K (spoke A p) := by
  have h := FactorialThreshold.image_cost (K := K) (V := Bi K V) (W := Dual K V)
    (test x) (spoke A p)
  rwa [(spoke_inj hA hx).eq_bot, finrank_bot,add_zero] at h

include hA hB hpeak in
lemma spoke_pair (hx : B x = 0) (hy : B y = 0)
    (hp : p x = 1) (hq : q' y = 1) (hpx : p y = 0) (hqx : q' x = 0) :
    finrank K (spoke A p) + finrank K (spoke A q') ≤ rk B := by
  let S := (spoke A p).map (test x)
  let U := S.comap B
  have hr : S ≤ LinearMap.range B := by
    rintro _ ⟨C,hC,rfl⟩
    exact spoke_row hA hB hpeak hC hx hp
  have hle : (spoke A q').map (test y) ≤ U.dualAnnihilator := by
    rintro _ ⟨D,hD,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨C,hC,he⟩ := (show B w ∈ S from hw)
    exact spoke_cross hA hB hpeak hC hD hx hy hp hq hpx hqx he.symm
  have hR : U.map B = S := Submodule.map_comap_eq_of_le hr
  have hK : LinearMap.ker B ≤ U := by
    intro w hw
    change B w ∈ S
    rw [LinearMap.mem_ker.mp hw]
    exact S.zero_mem
  have h1 := FactorialThreshold.image_cost (K := K) (V := V) (W := Dual K V) B U
  rw [hR, inf_eq_right.mpr hK] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h4 := B.finrank_range_add_finrank_ker
  unfold S at h1
  rw [test_full hA hp] at h1
  rw [test_full hA hq] at h2
  unfold rk
  omega

end BilinearExplosion
end
