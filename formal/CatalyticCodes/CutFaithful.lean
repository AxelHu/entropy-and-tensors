import CatalyticCodes.CutSlice

/-! # Full one-site support of a graph state and its local transforms -/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open ClosedStar GraphCoefficients GraphCovariance TensorCovariance SiteFactor
    BoxIntersection TensorProduct Module
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (i : V) (j : G.neighborSet i)
variable {X Y : V → Type*}
variable [∀ j, Fintype (G.neighborSet j)] [Fintype (Exterior G i)]
  [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
  [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)]

open CoordinateAction GraphIsometry
variable [Fintype V]

theorem faithful_graph [∀ k, AddCommGroup (X k)] (S : System G X)
    (girth : 5 ≤ G.egirth) (degree : ∀ k, 2 ≤ G.degree k) :
    Faithful G i j S.amplitude := by
  classical
  intro A ha
  let M := A.toMatrix'
  let N := atNeighbour G i j M
  let F := flatten G i S.amplitude
  have hz (x : ExteriorWords G X i → ℂ) : N.mulVec (F.mulVec x) = 0 := by
    rw [Matrix.mulVec_mulVec,show N*F=0 from ha,Matrix.zero_mulVec]
  have diag := (intrinsic_global G i S girth degree j M).mp (by
    rintro _ ⟨x,rfl⟩
    exact ⟨0,by rw [Matrix.mulVec_zero]; exact (hz x).symm⟩)
  apply LinearMap.toMatrix'.injective
  rw [map_zero]
  ext a b
  by_cases h : a = b
  · subst b
    let w : StarWords G X i :=
      ⟨0,Function.update (fun k : G.neighborSet i => (0 : X k.val)) j a⟩
    let z : ExteriorWords G X i := fun _ => 0
    have y := hz (Pi.single z 1)
    rw [Matrix.mulVec_single_one] at y
    unfold N at y
    rw [atNeighbour_mulVec] at y
    have t := congrFun y w
    have e : w.2 j = a := by simp [w]
    rw [actAt,e,Fintype.sum_eq_single a] at t
    · exact (mul_eq_zero.mp t).resolve_right (S.amplitude_ne_zero _)
    · intro b hb; rw [diag a b hb.symm,zero_mul]
  · exact diag a b h

theorem faithful_change
    (F : ∀ k, Matrix (Y k) (X k) ℂ) (H : ∀ k, Matrix (X k) (Y k) ℂ)
    (h : ∀ k, H k * F k = 1) (h' : ∀ k, F k * H k = 1)
    (U : Words X → ℂ) (W : Words Y → ℂ)
    (e : W = (kernel F).mulVec U) (hU : Faithful G i j U) :
    Faithful G i j W := by
  classical
  intro A ha
  let E := A.toMatrix'
  let D := H j.val * E * F j.val
  have hc : E * F j.val = F j.val * D := by
    dsimp [D]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,h',Matrix.one_mul]
  rw [e,change_flatten G i,← Matrix.mul_assoc,← Matrix.mul_assoc,
    atNeighbour_intertwine G i F j D E hc,Matrix.mul_assoc (inside G i F)] at ha
  have v := congrArg (fun P => inside G i H * P * (outside G i H).transpose) ha
  simp only [Matrix.mul_zero,Matrix.zero_mul] at v
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,inverse_inside G i F H h,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.transpose_mul,inverse_outside G i F H h,Matrix.transpose_one,
    Matrix.mul_one] at v
  have t : D.mulVecLin.toMatrix' = D := by
    ext a b
    rw [LinearMap.toMatrix'_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    rfl
  have z : D.mulVecLin = 0 := hU _ (by rw [t]; exact v)
  have zd : D = 0 := by
    rw [← t,z,map_zero]
  apply LinearMap.toMatrix'.injective
  rw [map_zero]
  change E = 0
  rw [← Matrix.mul_one E,← h',← Matrix.mul_assoc,hc,zd,Matrix.mul_zero,Matrix.zero_mul]

end
end CatalyticCodes.FactorCut
