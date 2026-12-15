import DiagonalDimension.Diminishing

/-! A lower bound for the sum of a source and a perturbation by forgetting selected coordinates. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable {G U : Type*} [AddCommGroup G] [AddCommGroup U] (μ : Law Ω) (ν : Law Γ)
  (X : Ω → G) (Y : Γ → G) (π : G →+ U)

theorem projection_gain :
    μ.H (fun x => π (X x)) + (ν.H Y - ν.H (fun y => π (Y y))) ≤ plus μ ν X Y := by
  let L := indep μ ν
  let k (p : Ω × Γ) := π (join X Y p)
  have h : L.H k = plus μ ν (fun x => π (X x)) (fun y => π (Y y)) := by
    unfold plus
    congr 1
    funext
    simp [k,join]
  have hl : μ.H (fun x => π (X x)) ≤ L.H k := h.symm ▸ plus_ge_left _ _ _ _
  have ht := CE_condition L k Prod.fst (join X Y)
  have he : CE L (finer k Prod.fst) (join X Y) = CE L (finer Prod.fst k) (join X Y) := by
    unfold CE
    rw [H_swap L k Prod.fst]
    congr 1
    exact L.H_congr fun _ _ => by simp only [finer,Prod.mk.injEq,and_comm]
  rw [he] at ht
  have hx : CE L (finer Prod.fst k) (join X Y) = ν.H Y - ν.H (fun y => π (Y y)) := by
    rw [CE_on_fst]
    have hu x : CE ν (fun y => k (x,y)) (fun y => join X Y (x,y)) =
        ν.H Y - ν.H (fun y => π (Y y)) := by
      unfold CE
      congr 1
      · refine ν.H_congr fun a b => ?_
        simp only [finer, k, join, Prod.mk.injEq, map_add, add_right_inj]
        exact ⟨And.right,fun h => ⟨congrArg π h,h⟩⟩
      · exact ν.H_congr fun _ _ => by simp [k,join]
    simp_rw [hu,mean_const]
  rw [hx] at ht
  have hb := H_couple L k (join X Y)
  have hm : L.H (finer k (join X Y)) = plus μ ν X Y :=
    L.H_congr fun _ _ => by
      simp only [finer,k,Prod.mk.injEq]
      exact ⟨And.right,fun h => ⟨congrArg π h,h⟩⟩
  linarith

end DiagonalDimension
