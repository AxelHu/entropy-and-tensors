import BinaryHyperplanes.Counting

/-! The intrinsic Gram identity, independent of the choice of basis. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable {B : V →ₗ[K] V →ₗ[K] W} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional K V] [FiniteDimensional K W] [DecidableEq ι] [Fintype ι] in
theorem extend (s : ∀ x y, B x y = B y x) (b : Basis ι K V) (z : Dual K W)
    (Z : Finset (Dual K W))
    (g : ∀ i j, (∑ c ∈ Z, c (B (b i) (b i)) * c (B (b j) (b j))) = z (B (b i) (b j)))
    (x y : V) : (∑ c ∈ Z, c (B x x) * c (B y y)) = z (B x y) := by
  have spread (a : V) (h : ∀ j, (∑ c ∈ Z, c (B a a) * c (B (b j) (b j))) = z (B a (b j)))
      (d : V) : (∑ c ∈ Z, c (B a a) * c (B d d)) = z (B a d) := by
    let f := ∑ c ∈ Z, c (B a a) • c.comp (diagonal B s)
    have feval (v : V) : f v = ∑ c ∈ Z, c (B a a) * c (B v v) := by
      unfold f
      rw [LinearMap.sum_apply]
      rfl
    have he : f = z.comp (B a) :=
      b.ext (fun i => (feval (b i)).trans (h i))
    exact (feval d).symm.trans (LinearMap.congr_fun he d)
  refine spread x ?_ y
  intro i
  rw [s x (b i)]
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans (spread _ (g i) x)

variable [Fintype (Dual K W)]
omit [FiniteDimensional K V] in
theorem intrinsic (s : ∀ x y, B x y = B y x)
    (h : Regular B) (dim : finrank K V + 1 = finrank K W) (big : 4 ≤ finrank K W)
    (b : Basis ι K V) (e : W)
    (even : ∑ _c ∈ defects (table B b) e, (1 : K) = 0) :
    ∃ z : Dual K W, z ≠ 0 ∧ (∀ x, z (B x x) = 0) ∧
      ∀ x y, (∑ c ∈ defects (table B b) e, c (B x x) * c (B y y)) = z (B x y) := by
  let f := diagonal B s
  have inj : Injective f := diag_inj s h
  obtain ⟨z,nz,ann,uni⟩ := normal_of_map f inj dim
  have zz (x : V) : z (B x x) = 0 := (ann _).mpr ⟨x,rfl⟩
  refine ⟨z,nz,zz,extend s b z _ ?_⟩
  have a : ∀ i j, table B b i j = table B b j i := fun i j => s _ _
  have u (c : Dual K W) (hc : ∀ i, c (table B b i i) = 0) : c = 0 ∨ c = z := by
    have cf : c.comp f = 0 := b.ext hc
    exact uni c (fun x => LinearMap.congr_fun cf x)
  have sur (d : ι → K) : ∃ c : Dual K W, ∀ i, c (table B b i i) = d i := by
    obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    refine ⟨(b.constr K d).comp l,fun i => ?_⟩
    change (b.constr K d) (l (f (b i))) = _
    rw [show l (f (b i)) = b i from LinearMap.congr_fun hl (b i),Basis.constr_basis]
  rw [finrank_eq_card_basis b] at dim
  exact gram a dim.symm big z nz (fun i => zz (b i)) u sur e even
end BinaryHyperplanes
