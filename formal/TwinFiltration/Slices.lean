import TwinFiltration.Simultaneous
import LayerCriterion.Patch
import LayerPacking.Pack

/-! The arithmetical layer criterion turns the universal channels into
a sum of multilinear maps descending one input at a time. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
  {W : Type*} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution
open LayerCriterion

lemma arithmetic_int : Arithmetic ℤ := by
  intro m hm a b
  haveI := hm.isPrime
  obtain ⟨s,hs⟩ := Int.gcd_dvd_left a b
  obtain ⟨r,hr⟩ := Int.gcd_dvd_right a b
  by_cases hg : (a.gcd b : ℤ) = 0
  · rw [hg,zero_mul] at hr
    exact Or.inl ⟨1,Ideal.one_notMem m,by rw [hr];simp⟩
  have e : 1 = s*a.gcdA b+r*a.gcdB b := by
    apply mul_left_cancel₀ hg
    rw [mul_one,mul_add,←mul_assoc,←mul_assoc,←hs,←hr,←Int.gcd_eq_gcd_ab]
  generalize hd : ((a.gcd b):ℤ) = d at hs hr
  by_cases h : s ∈ m
  · have nr : r ∉ m := by
      intro h'
      exact Ideal.one_notMem m (e.symm ▸ m.add_mem (m.mul_mem_right _ h) (m.mul_mem_right _ h'))
    exact Or.inr ⟨r,nr,s,by rw [hr,hs];ring⟩
  exact Or.inl ⟨s,h,r,by rw [hr,hs];ring⟩

lemma absolute {A : Type*} [AddCommGroup A] (a : ℤ) (x : A) :
    a • x = 0 ↔ a.natAbs • x = 0 := by
  rcases Int.natAbs_eq a with e|e
  · conv_lhs => rw [e,natCast_zsmul]
  conv_lhs => rw [e,neg_smul,natCast_zsmul,neg_eq_zero]

theorem universal_layers (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (hz : Vanishes T U) (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    {K : ∀ i, Submodule ℤ (X i)} (hc : ∀ i, Channel p u (U i) (K i)) :
    Layer (fun i => (K i).mkQ) T := by
  intro r y hy
  apply (absolute r _).mpr
  have h : ∀ i, r.natAbs • (K i).mkQ (y i) = 0 := fun i => (absolute r _).mp (hy i)
  by_cases hr : r.natAbs = 0
  · simp [hr]
  obtain ⟨t,a,h₀,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr p hp.ne_one
  rw [e] at h ⊢
  rw [mul_comm,mul_smul,vanish_at (x:=y) hz hu hk hc (fun i => coeff hp (hX i) h₀ (h i)),
    smul_zero]

theorem universal_slices [∀ i, Finite (X i)] (hp : p.Prime) (hX : ∀ i, Primary p (X i))
    (hz : Vanishes T U) (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    {K : ∀ i, Submodule ℤ (X i)} (hc : ∀ i, Channel p u (U i) (K i)) :
    T ∈ Slices W (fun i => (K i).mkQ) := by
  letI : ∀ i, Finite (X i ⧸ K i) := fun i => Finite.of_surjective _ (K i).mkQ_surjective
  letI : ∀ i, Module.Finite ℤ (X i ⧸ K i) := fun i => Module.Finite.of_finite
  letI : ∀ i, Module.FinitePresentation ℤ (X i ⧸ K i) := fun i =>
    Module.finitePresentation_of_finite ℤ _
  exact (arithmetical_layer_criterion arithmetic_int _ (fun i => (K i).mkQ_surjective) T).mp
    (universal_layers hp hX hz hu hk hc)

#print axioms universal_slices

end
end TwinFiltration.Tensor
