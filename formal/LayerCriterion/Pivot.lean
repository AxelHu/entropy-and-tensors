import BiasCompression.CyclicLift
/-! A common maximal prime-power pivot on one of three channel groups.
The extra integer multiplier kills every other primary component. -/
namespace LayerCriterion
open Finset Submodule
noncomputable section
variable {X : Type*} [AddCommGroup X]

lemma common_pivot [Finite X] [Nontrivial X] :
    ∃ n : ℕ, IsPrimePow n ∧ ∃ π : X →ₗ[ℤ] ZMod n, Function.Surjective π ∧
      ∃ t : ℕ, (t : ZMod n) = 1 ∧ ∀ x : X, n • t • x = 0 := by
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
  let s := univ.filter (fun j => p i ≠ p j)
  let m := ∏ j ∈ s, p j ^ a j
  have hm : Nat.Coprime n m := Nat.Coprime.prod_right (fun j hj =>
    Nat.coprime_pow_primes _ _ (hp i) (hp j) (mem_filter.mp hj).2)
  haveI : NeZero n := ⟨by have := hn.one_lt; omega⟩
  let u := ZMod.unitOfCoprime m hm.symm
  let t := m * ((↑(u⁻¹) : ZMod n).val)
  refine ⟨t,?_,fun x => ?_⟩
  · simp only [t, Nat.cast_mul, ZMod.natCast_zmod_val]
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


universe u
variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def Pivot (n : ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  ∃ π : A →ₗ[ℤ] ZMod n, Function.Surjective π

lemma on_one {n : ℕ} [NeZero n] (hn : IsPrimePow n)
    (π : A × B × C →ₗ[ℤ] ZMod n) (sur : Function.Surjective π) :
    Pivot n A ∨ Pivot n B ∨ Pivot n C := by
  obtain ⟨p,k,hp,hk,he⟩ := hn
  have hpn : Nat.Prime p := Nat.prime_iff.mpr hp
  have hpdiv : p ∣ n := by rw [← he]; exact dvd_pow_self _ hk.ne'
  haveI : Fact (Nat.Prime p) := ⟨hpn⟩
  let μ := ZMod.castHom hpdiv (ZMod p)
  have r {G : Type u} [AddCommGroup G] (f : G →ₗ[ℤ] ZMod n)
      (x : G) (h : μ (f x) ≠ 0) : Pivot n G := by
    have co : Nat.Coprime p (f x).val := hpn.coprime_iff_not_dvd.mpr (by
      intro hd
      apply h
      rw [← ZMod.natCast_zmod_val (f x), map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd])
    have un : IsUnit (f x) := by
      rw [← ZMod.natCast_zmod_val (f x),ZMod.isUnit_iff_coprime]
      exact he ▸ co.symm.pow_right k
    obtain ⟨u,hu⟩ := un
    refine ⟨f,fun z => ⟨(z * (↑u⁻¹ : ZMod n)).val • x, ?_⟩⟩
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,← hu,mul_assoc,Units.inv_mul, mul_one]
  obtain ⟨⟨x,y,z⟩,hx⟩ := sur 1
  by_cases a : μ (π (x,0,0)) ≠ 0
  · exact Or.inl (r (π.comp (LinearMap.inl ℤ A (B × C))) x a)
  by_cases b : μ (π (0,y,0)) ≠ 0
  · exact Or.inr (Or.inl (r (π.comp ((LinearMap.inr ℤ A (B × C)).comp
      (LinearMap.inl ℤ B C))) y b))
  refine Or.inr (Or.inr (r (π.comp ((LinearMap.inr ℤ A (B × C)).comp
      (LinearMap.inr ℤ B C))) z ?_))
  change μ (π (0,0,z)) ≠ 0
  have e := congrArg μ hx
  push Not at a b
  rw [show (x,y,z) = (x,0,0)+(0,y,0)+(0,0,z) by simp, map_add, map_add,
      map_add, map_add,a,b,zero_add,zero_add,map_one] at e
  exact e ▸ one_ne_zero

end
end LayerCriterion
