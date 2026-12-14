import LayerCriterion.Transform
import LayerCriterion.Board

/-! The unrestricted two-slot splitting test forces principal DCC. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

lemma first (T : Rows R I) (ht : T ∈ Slot _ (fun _ => project) true) (i : I) :
    ∃ d : Space R I →ₗ[R] FreeOn R I,
      ∀ y, d y = (T (point (basis (unit R i)) (basis y))).val.1 i := by
  let z := basis (unit R i)
  let L := (LinearMap.proj i).comp ((LinearMap.fst R (I → FreeOn R I) (I → FreeOn R I)).comp
    ((frame R I).subtype.comp (T.toLinearMap (fun _ => z) true)))
  have h (y) : L y = (T (point z y)).val.1 i := by
    have p : Function.update (fun _ : Bool => z) true y = point z y := by
      funext k;cases k <;> simp [point]
    change (T (Function.update _ _ _)).val.1 i = _
    rw [p]
  obtain ⟨d,hd⟩ := descend L (fun y hy => by rw [h, ht _ (by simpa [point] using hy)];rfl)
  exact ⟨d,fun _ => (hd _).trans (h _)⟩

lemma second (T : Rows R I) (ht : T ∈ Slot _ (fun _ => project) false) (j : I) :
    ∃ d : Space R I →ₗ[R] FreeOn R I,
      ∀ x, d x = (T (point (basis x) (basis (unit R j)))).val.2 j := by
  let z := basis (unit R j)
  let L := (LinearMap.proj j).comp ((LinearMap.snd R (I → FreeOn R I) (I → FreeOn R I)).comp
    ((frame R I).subtype.comp (T.toLinearMap (fun _ => z) false)))
  have h (x) : L x = (T (point x z)).val.2 j := by
    have p : Function.update (fun _ : Bool => z) false x = point x z := by
      funext k;cases k <;> simp [point]
    change (T (Function.update _ _ _)).val.2 j = _
    rw [p]
  obtain ⟨d,hd⟩ := descend L (fun x hx => by rw [h, ht _ (by simpa [point] using hx)];rfl)
  exact ⟨d,fun _ => (hd _).trans (h _)⟩

theorem stops_of_transform
    (h : (transform : Rows R Board) ∈ Slices _ (fun _ => project)) : Stops R := by
  rw [Slices, iSup_bool_eq, Submodule.mem_sup] at h
  obtain ⟨U,hU,V,hV,e⟩ := h
  choose g hg using first U hU
  choose k hk using second V hV
  apply board g k
  intro i j
  rw [hg,hk]
  let z := point (basis (unit R i)) (basis (unit R j))
  change read j ((U z).val.1 i) + read i ((V z).val.2 j) = 1
  have t : read j ((V z).val.1 i) = read i ((V z).val.2 j) := (V z).property _ _
  rw [← t,← map_add]
  change read j (((U + V) z).val.1 i) = 1
  rw [e]
  change read j ((read i (basis (unit R i))) • basis (unit R j)) = 1
  rw [read_basis,one_smul,read_basis]

#print axioms stops_of_transform

end
end LayerCriterion.Chase
