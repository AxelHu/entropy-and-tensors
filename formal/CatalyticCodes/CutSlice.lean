import CatalyticCodes.CutBasis

/-! # The column space, its operator space and faithfulness -/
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

def cut (U : Words X → ℂ) :=
  (rows G i j X).symm.toLinearMap.comp (flatten G i U).mulVecLin

omit [∀ k, DecidableEq (X k)] in
@[simp] theorem cut_apply (U : Words X → ℂ) (x : ExteriorWords G X i → ℂ) :
    rows G i j X (cut G i j U x) = (flatten G i U).mulVec x := by
  simp [cut]

def sitePreservers (U : Words X → ℂ) := preservers (cut G i j U).range

theorem mem_sitePreservers (U : Words X → ℂ) (D : Module.End ℂ (X j.val → ℂ)) :
    D ∈ sitePreservers G i j U ↔
      CoordinateAction.Preserves (flatten G i U) (atNeighbour G i j D.toMatrix') := by
  unfold sitePreservers
  rw [mem_preservers]
  constructor
  · rintro h _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := h _ ⟨x,rfl⟩
    refine ⟨y,?_⟩
    simpa only [rows_act,cut_apply] using congrArg (rows G i j X) hy
  · rintro h _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := h _ ⟨x,rfl⟩
    refine ⟨y,(rows G i j X).injective ?_⟩
    rw [rows_act,cut_apply,cut_apply]
    exact hy

/-- No nonzero single-site endomorphism kills every column of this cut. -/
def Faithful (U : Words X → ℂ) : Prop :=
  ∀ A : Module.End ℂ (X j.val → ℂ),
    (atNeighbour G i j A.toMatrix') * (flatten G i U) = 0 → A = 0

theorem faithful_iff (U : Words X → ℂ) : Faithful G i j U ↔
    Function.Injective (restrictSite (cut G i j U).range) := by
  classical
  rw [injective_iff_map_eq_zero]
  have bridge (A : Module.End ℂ (X j.val → ℂ)) (x : ExteriorWords G X i → ℂ) :
      rows G i j X (act _ A (cut G i j U x)) =
        ((atNeighbour G i j A.toMatrix') * flatten G i U).mulVec x := by
    rw [rows_act,cut_apply,Matrix.mulVec_mulVec]
  constructor
  · intro h A hA
    apply h
    ext w z
    have a : act _ A (cut G i j U (Pi.single z 1)) = 0 :=
      LinearMap.congr_fun hA ⟨_,⟨_,rfl⟩⟩
    have b := bridge A (Pi.single z 1)
    rw [a,map_zero,Matrix.mulVec_single_one] at b
    exact congrFun b.symm w
  · intro h A hA
    apply h
    apply LinearMap.ext
    rintro ⟨_,⟨x,rfl⟩⟩
    change act _ A (cut G i j U x) = 0
    apply (rows G i j X).injective
    rw [bridge,hA,map_zero,Matrix.zero_mulVec]

end
end CatalyticCodes.FactorCut
