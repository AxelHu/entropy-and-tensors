import SliceDescent.CubicExact

/-! From a zero box to a cubic decomposition, and numerical strength. -/
namespace SliceDescent.Cubic
open Finset Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {R J : Type*} [Fintype R] [Fintype J]

/-- Use this only for cubics, where the set of lengths is nonempty. -/
def strength (f : V → K) := sInf {r | HasStrength f (Fin r)}

lemma to_fin {f : V → K} (h : HasStrength f R) : HasStrength f (Fin (Fintype.card R)) := by
  let e := (Fintype.equivFin R).symm
  obtain ⟨A,q,hq⟩ := h
  refine ⟨(LinearEquiv.funCongrLeft K K e).toLinearMap.comp A, q ∘ e, ?_⟩
  intro x
  exact (hq x).trans (e.sum_comp (fun j => A x j * q j x x)).symm

lemma le {f : V → K} (h : HasStrength f R) : strength f ≤ Fintype.card R :=
  Nat.sInf_le (show Fintype.card R ∈ {r | HasStrength f (Fin r)} from to_fin h)

theorem of_box [FiniteDimensional K V] (t : Tri K (Fin 3 → V)) (B : Fin 3 → Submodule K V)
    (h : Vanish (fun x => t x x x) B) :
    strength (fun x => t x x x) ≤ bill B := by
  let D (j : Fin 3) := V ⧸ B j
  let I := Σ j, Fin (finrank K (D j))
  let b (j) := (Module.finBasis K (D j)).equivFun
  let A : (Fin 3 → V) →ₗ[K] (I → K) := LinearMap.pi fun u =>
    (LinearMap.proj u.2 : (Fin (finrank K (D u.1)) → K) →ₗ[K] K).comp
      ((b u.1).toLinearMap.comp ((B u.1).mkQ.comp (LinearMap.proj u.1)))
  have hv (x : Fin 3 → V) (hx : A x = 0) : t x x x = 0 := by
    apply h
    intro j
    apply (Submodule.Quotient.mk_eq_zero (B j)).mp
    apply (b j).injective
    rw [map_zero]
    exact funext fun l => congrFun hx ⟨j,l⟩
  apply (le (of_vanish t A hv)).trans
  simp only [I,Fintype.card_sigma,Fintype.card_fin,bill]
  apply sum_le_sum
  intro i _
  have hd : finrank K (D i) + finrank K (B i) = finrank K V :=
    Submodule.finrank_quotient_add_finrank (B i)
  unfold cod
  omega

theorem strength_le_sr (T : (Fin 3 → J) → K) :
    strength (form T) ≤ sr K (form T) := by
  obtain ⟨B,hB,h⟩ := optimal K (form_zero T)
  rw [h]
  have e : (fun x => array T x x x) = form T := funext (array_form T)
  exact e ▸ of_box (array T) B (by rwa [e])

/-- Allowing each linear factor to mix the three blocks does not
save any terms. -/
theorem equals (T : (Fin 3 → J) → K) :
    strength (form T) = sr K (form T) := by
  refine le_antisymm (strength_le_sr T) ?_
  have h : HasStrength (form T) (Fin (strength (form T))) :=
    Nat.sInf_mem (s:={r | HasStrength (form T) (Fin r)}) ⟨_,to_fin (upper T)⟩
  obtain ⟨A,hA⟩ := h.vanish
  apply (triangular T A.ker (fun x hx => hA x hx)).trans
  have he := A.finrank_range_add_finrank_ker
  have hr := A.range.finrank_le
  rw [finrank_pi,Fintype.card_fin] at hr
  unfold cod
  omega

theorem extend_equals (L : Type*) [Field L] [Algebra K L] (T : (Fin 3 → J) → K) :
    strength (extend L T) = sr L (extend L T) := by
  have h : extend L T = form (fun u => algebraMap K L (T u)) := by
    ext x
    simp [extend,form,Algebra.smul_def]
  rw [h]
  exact equals _

end
end SliceDescent.Cubic
