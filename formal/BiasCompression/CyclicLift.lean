import Mathlib.GroupTheory.FiniteAbelian.Basic
import BiasCompression.Length
/-! Splitting one prime-power direct factor compatibly with subgroups
whose projection onto it is all of the factor. -/
namespace BiasCompression
open Finset Submodule
noncomputable section
variable {X : Type*} [AddCommGroup X]

lemma pivot [Finite X] [Nontrivial X] :
    ∃ n : ℕ, IsPrimePow n ∧ ∃ π : X →ₗ[ℤ] ZMod n, Function.Surjective π ∧
      ∀ x : X, π x = 1 → ∃ t : ℕ, π (t • x) = 1 ∧ n • t • x = 0 := by
  classical
  obtain ⟨ι,f,p,hp,a,⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite X
  let e := e₀.trans (DirectSum.addEquivProd (fun i => ZMod (p i ^ a i)))
  have hn : ∃ i, a i ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := exists_ne (0:X)
    apply hx
    apply e.injective
    funext i
    have hc : Subsingleton (ZMod (p i ^ a i)) := by rw [h i,pow_zero]; infer_instance
    exact hc.elim _ _
  obtain ⟨i₀,hi₀⟩ := hn
  obtain ⟨i,_,hi⟩ := univ.exists_max_image a ⟨i₀, mem_univ _⟩
  let n := p i ^ a i
  have hn : IsPrimePow n := (hp i).isPrimePow.pow (by have := hi i₀ (mem_univ _);omega)
  let π : X →ₗ[ℤ] ZMod n := (LinearMap.proj i).comp e.toIntLinearEquiv.toLinearMap
  refine ⟨n, hn, π, fun z => ⟨e.symm (Pi.single i z),?_⟩, ?_⟩
  · change (e (e.symm (Pi.single i z))) i = z
    rw [e.apply_symm_apply, Pi.single_eq_same]
  intro x hx
  let s := univ.filter (fun j => p i ≠ p j)
  let m := ∏ j ∈ s, p j ^ a j
  have hm : Nat.Coprime n m := Nat.Coprime.prod_right (fun j hj =>
    Nat.coprime_pow_primes _ _ (hp i) (hp j) (mem_filter.mp hj).2)
  haveI : NeZero n := ⟨by have := hn.one_lt; omega⟩
  let u := ZMod.unitOfCoprime m hm.symm
  let t := m * ((↑(u⁻¹) : ZMod n).val)
  refine ⟨t,?_,?_⟩
  · rw [map_nsmul, hx, nsmul_eq_mul, mul_one]
    simp only [t, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [← ZMod.coe_unitOfCoprime m hm.symm]
    exact Units.mul_inv u
  apply e.injective
  rw [map_nsmul, map_nsmul,map_zero]
  funext j
  have hd : p j ^ a j ∣ n*t := by
    by_cases h : p i = p j
    · exact dvd_mul_of_dvd_left ((congrArg (· ^ a j) h).symm ▸
        pow_dvd_pow (p i) (hi j (mem_univ _))) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_prod_of_mem (fun j => p j ^ a j) (mem_filter.mpr ⟨mem_univ j,h⟩)) _) _
  change n • t • (e x j) = (0 : ZMod (p j ^ a j))
  rw [← mul_smul, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]

def sectionOf {n : ℕ} (x : X) (hx : n • x = 0) : ZMod n →ₗ[ℤ] X :=
  (ZMod.lift n ⟨zmultiplesHom X x, by simpa using hx⟩).toIntLinearMap

lemma sectionOf_nat {n : ℕ} (x : X) (hx : n • x = 0) (t : ℕ) :
    sectionOf x hx (t : ZMod n) = t • x := by
  change ZMod.lift n ⟨zmultiplesHom X x, by simpa using hx⟩ (t : ZMod n) = t • x
  rw [← Int.cast_natCast t, ZMod.lift_coe]
  simp

lemma sec {n : ℕ} [NeZero n] (π : X →ₗ[ℤ] ZMod n) (x : X)
    (hx : n • x = 0) (hπ : π x = 1) (z : ZMod n) :
    π (sectionOf x hx z) = z := by
  nth_rw 1 [← ZMod.natCast_zmod_val z]
  rw [sectionOf_nat,map_nsmul,hπ,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

end
end BiasCompression
