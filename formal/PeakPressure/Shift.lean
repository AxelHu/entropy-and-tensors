import PeakPressure.Clocks

/-! Cyclically moving the prefix at a peak to the end. The rotation loses at most a length factor. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable (a b : ι → ℝ)

theorem peak_app (v z : List ι) : peak a b (v++z) =
    max (peak a b v + total b z) (total a v + peak a b z) := by
  induction v with
  | nil => simp [peak,total, max_eq_right (right_le a b z)]
  | cons i v ih =>
    rw [List.cons_append, peak, total_app, ih, peak, total,
        add_max, max_add, ← max_assoc, ← add_assoc, ← add_assoc, ← add_assoc]

theorem shift {v z : List ι} (h : peak a b (v++z) = total a v + total b z) :
    peak a b (z++v) = max (total b (z++v)) (total a (z++v)) := by
  have hv := (le_max_left (peak a b v + total b z) (total a v + peak a b z))
  have hz := (le_max_right (peak a b v + total b z) (total a v + peak a b z))
  rw [← peak_app, h] at hv hz
  have hv' := le_antisymm (le_of_add_le_add_right hv) (left_le a b v)
  have hz' := le_antisymm (le_of_add_le_add_left hz) (right_le a b z)
  rw [peak_app,hv',hz',total_app,total_app]

def turn (w : List ι) : List ι × ℕ :=
  let v := (attain a b w).choose
  let z := (attain a b w).choose_spec.choose
  (z ++ v, z.length)

theorem turn_spec (w : List ι) :
    let u := (turn a b w).1
    (turn a b w).2 ≤ w.length ∧ u.length = w.length ∧
    total a u = total a w ∧ total b u = total b w ∧
    peak a b u = max (total b w) (total a w) ∧
    u.drop (turn a b w).2 ++ u.take (turn a b w).2 = w := by
  let v := (attain a b w).choose
  let z := (attain a b w).choose_spec.choose
  have h : w = v ++ z ∧ peak a b w = total a v + total b z :=
    (attain a b w).choose_spec.choose_spec
  have h' : peak a b (v++z) = total a v + total b z := h.1 ▸ h.2
  change z.length ≤ w.length ∧ (z++v).length = w.length ∧
    total a (z++v) = total a w ∧ total b (z++v) = total b w ∧
    peak a b (z++v) = max (total b w) (total a w) ∧
    (z++v).drop z.length ++ (z++v).take z.length = w
  rw [shift a b h',h.1]
  simp [add_comm]

theorem rotate {n : ℕ} {A B : ℝ} (W : Finset (List ι))
    (hW : ∀ w ∈ W, w.length = n ∧ total a w = A ∧ total b w = B) :
    ∃ V : Finset (List ι), W.card ≤ V.card * (n+1) ∧
      ∀ w ∈ V, w.length = n ∧ total a w = A ∧ total b w = B ∧ peak a b w = max B A := by
  classical
  let V := W.image (fun w => (turn a b w).1)
  refine ⟨V, ?_, ?_⟩
  · rw [← card_range (n+1), ← card_product]
    refine card_le_card_of_injOn (turn a b) ?_ ?_
    · intro w hw
      exact mem_product.mpr ⟨mem_image_of_mem _ hw, mem_range.mpr (by
        rw [← (hW w hw).1]; exact Nat.lt_succ_iff.mpr (turn_spec a b w).1)⟩
    · intro w _ u _ e
      have hw := (turn_spec a b w).2.2.2.2.2
      rw [e] at hw
      exact hw.symm.trans (turn_spec a b u).2.2.2.2.2
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨_,hl,ha,hb,hp,_⟩ := turn_spec a b v
    obtain ⟨e,f,g⟩ := hW v hv
    exact ⟨hl.trans e,ha.trans f,hb.trans g,by rw [hp,f,g]⟩

end PeakPressure
