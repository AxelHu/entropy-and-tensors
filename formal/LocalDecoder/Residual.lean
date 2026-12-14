import LocalDecoder.Threshold

/-! A single upgraded label works for all maps, even into an arbitrary
abelian group. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

namespace Fixed
open BiasCompression LayerPacking

variable {C D : Code ι} [NeZero p]

lemma short_lift (h : Window C d e) :
    ∃ v : Input p C, Code.obs p C v = (p^e:ℕ) ∧ p^d • v = 0 := by
  classical
  rcases h.attained with rfl|⟨i,rfl⟩
  · refine ⟨0,?_,smul_zero _⟩
    rw [map_zero]; exact (ZMod.natCast_self _).symm
  let x := fun j => if j=i then (p:ℤ)^(C.N i-d) else 0
  refine ⟨project p C.N x,?_,?_⟩
  · rw [Code.obs_project]
    simp [raw,x,mul_ite,pow_add]
  rw [←map_nsmul,proj_zero]
  intro j
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,x]
  by_cases h : j = i
  · subst j
    simp only [if_true,←pow_add]
    exact pow_dvd_pow _ (by omega)
  simp [h,dv]

variable {W : Type*} [AddCommGroup W] {x₀ : Input p C}
    (hx : Code.obs p C x₀ = 1)
    (f : Input p C →ₗ[ℤ] W) (hf : ∀ u ∈ Code.U p C, p^d • f u = 0)

include hx hf in
lemma period (h : Window C d e) : p^(d+e) • f x₀ = 0 := by
  obtain ⟨v,hv,k⟩ := short_lift (p:=p) h
  have s := hf (p^e • x₀ - v) (by
    change Code.obs p C _ = 0
    rw [map_sub,map_nsmul,hx,hv,nsmul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_nsmul,smul_sub,←map_nsmul f (p^d) v,k,map_zero,sub_zero,←mul_smul,←pow_add] at s
  exact s

include hx hf in
lemma residual_zero (h : Window C d e) (x : Input p C) :
    p^d • (f - (sectionOf (f x₀) (period hx f hf h)).comp (upgrade p h)) x = 0 := by
  let a := (Code.obs p C x).val
  let b := (upgrade p h x).val
  have g := hf (x - a • x₀) (by
    change Code.obs p C _ = 0
    rw [map_sub,map_nsmul,hx,nsmul_eq_mul,mul_one];simp [a])
  rw [map_sub,map_nsmul,smul_sub,sub_eq_zero] at g
  have r : dv p e ((a:ℤ) - b) := residue h x _ (dv.uncast _).symm
  obtain ⟨w,hw⟩ := r
  have h₀ : p^e • p^d • f x₀ = 0 := by rw [smul_comm,←mul_smul,←pow_add,period hx f hf h]
  have z : a • p^d • f x₀ = b • p^d • f x₀ := by
    rw [←natCast_zsmul (n:=a),←natCast_zsmul (n:=b)]
    apply sub_eq_zero.mp
    rw [←sub_smul,hw,mul_comm,mul_smul,←Nat.cast_pow,natCast_zsmul,h₀,smul_zero]
  have v := sectionOf_nat (f x₀) (period hx f hf h) b
  unfold b at v
  rw [ZMod.natCast_zmod_val] at v
  rw [LinearMap.sub_apply,LinearMap.comp_apply,v,smul_sub,g,sub_eq_zero,
    smul_comm,smul_comm (p^d)]
  exact z

end Fixed

end
end LocalDecoder
