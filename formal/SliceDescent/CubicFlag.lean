import SliceDescent.CubicStrength

/-! Triangularizing a mixed linear zero space without assuming that
the field is infinite. The two successive finite differences use
only addition and subtraction and extract exactly the mixed term. -/
namespace SliceDescent.Cubic
open Finset Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {J : Type*} [Fintype J]

theorem difference (T : (Fin 3 → J) → K) (w x y : Fin 3 → J → K)
    (x0 : x 0 = 0) (y0 : y 0 = 0) (y1 : y 1 = 0) :
    form T ![w 0,x 1,y 2] =
      form T (w+x+y) - form T (w+x) - form T (w+y) + form T w := by
  simp only [form,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  simp only [Fin.prod_univ_three,Pi.add_apply,x0,y0,y1,Pi.zero_apply,
    show ![w 0,x 1,y 2] 0 = w 0 from rfl, show ![w 0,x 1,y 2] 1 = x 1 from rfl,
    show ![w 0,x 1,y 2] 2 = y 2 from rfl]
  ring

theorem triangular (T : (Fin 3 → J) → K) (M : Submodule K (Fin 3 → J → K))
    (h : ∀ x ∈ M, form T x = 0) : sr K (form T) ≤ cod M := by
  let P (i : Fin 3) := (LinearMap.proj i : (Fin 3 → J → K) →ₗ[K] (J → K))
  let a := (P 0).comp M.subtype
  let b := ((P 1).comp M.subtype).comp a.ker.subtype
  let c := (((P 2).comp M.subtype).comp a.ker.subtype).comp b.ker.subtype
  let B : Fin 3 → Submodule K (J → K) := ![a.range,b.range,c.range]
  have hc : Function.Injective c := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (show x.val.val.val 0 = 0 from x.val.property).trans
        (show y.val.val.val 0 = 0 from y.val.property).symm
    · exact (show x.val.val.val 1 = 0 from x.property).trans
        (show y.val.val.val 1 = 0 from y.property).symm
    · exact e
  have hz : Vanish (form T) B := by
    intro p hp
    obtain ⟨w,hw⟩ := (show p 0 ∈ a.range from hp 0)
    obtain ⟨x,hx⟩ := (show p 1 ∈ b.range from hp 1)
    obtain ⟨y,hy⟩ := (show p 2 ∈ c.range from hp 2)
    have eq : p = ![w.val 0,x.val.val 1,y.val.val.val 2] := by
      funext i
      fin_cases i
      · exact hw.symm
      · exact hx.symm
      · exact hy.symm
    rw [eq,difference T w.val x.val.val y.val.val.val x.property y.val.property y.property]
    have m := M.add_mem w.property x.val.property
    rw [h _ (M.add_mem m y.val.val.property),h _ m,h _ (M.add_mem w.property y.val.val.property),
      h _ w.property]
    simp
  apply (sr_le hz).trans
  have a' := a.finrank_range_add_finrank_ker
  have b' := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=a.ker) (V₂:=J→K) b
  have c' := LinearMap.finrank_range_of_inj (R:=K) (M:=b.ker) (N:=J→K) (f:=c) hc
  have ca := cod_eq a.range
  have cb := cod_eq b.range
  have cc := cod_eq c.range
  have he := cod_eq M
  rw [Module.finrank_pi_fintype] at he
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  rw [bill,Fin.sum_univ_three]
  change cod a.range + cod b.range + cod c.range ≤ cod M
  omega

end
end SliceDescent.Cubic
