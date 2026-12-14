import SliceDescent.Twist
import SliceDescent.Simple

/-! Coordinates of an arbitrary twist. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d n N : ℕ}
    {J : Type*} [Fintype J]
variable (b : Basis J K (Fin n → L)) (ℓ : L →ₗ[K] K)
    (f : (Fin d → ℕ) → Fin d → (L ≃ₐ[K] L))

def coeffs (u : Fin d → J) := twisted n ℓ f (fun i => b (u i))

lemma coeffs_form (x : Fin d → J → K) :
    form (coeffs b ℓ f) x = twisted n ℓ f (fun i => b.equivFun.symm (x i)) := by
  unfold form coeffs twisted graded
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [Basis.equivFun_symm_apply,map_sum,map_smul]
  rw [Fintype.prod_sum, map_sum]
  apply sum_congr rfl
  intro u _
  rw [prod_smul,map_smul,smul_eq_mul,mul_comm]

lemma coord_change {V U : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [FiniteDimensional K V] [FiniteDimensional K U]
    {I : Type*} [Fintype I] (e : V ≃ₗ[K] U)
    {D : Type*} [Zero D] {T : (I → U) → D} {S : (I → V) → D}
    (he : ∀ x, S x = T (e ∘ x)) (hz : S 0 = 0) :
    sr K T ≤ sr K S := by
  obtain ⟨B,hB,h⟩ := optimal K hz
  let A (i : I) := (B i).map e.toLinearMap
  have hv : Vanish T A := by
    intro y hy
    choose x hx hw using hy
    rw [← show e ∘ x = y from funext hw, ← he]
    exact hB x hx
  apply (sr_le hv).trans
  rw [h,bill,bill]
  apply sum_le_sum
  intro i _
  unfold cod A
  rw [e.finrank_eq, ← (Submodule.equivMapOfInjective e.toLinearMap e.injective (B i)).finrank_eq]

lemma coeffs_rank [FiniteDimensional K L] (hd : 2 ≤ d) (hn : 0 < n) (hℓ : ℓ ≠ 0) :
    sr K (form (coeffs b ℓ f)) = n * finrank K L := by
  letI : NeZero d := ⟨by omega⟩
  let p : Fin d := ⟨0,by omega⟩
  let q : Fin d := ⟨1,by omega⟩
  have hp : p ≠ q := fun h => zero_ne_one (congrArg Fin.val h)
  rw [← twist_rank hn hp hℓ f]
  apply le_antisymm
  · exact coord_change b.equivFun (fun x => by
      rw [coeffs_form]; simp) (twisted_zero ℓ f p _ rfl)
  · exact coord_change b.equivFun.symm (coeffs_form b ℓ f) (form_zero _)

end
end SliceDescent
