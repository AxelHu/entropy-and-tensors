import Anticipation.Layout

/-! A binary stream with sparse look-ahead. The front bits can move to marked sites. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

abbrev Stream := ℕ → Bool
abbrev Pixel := Bool × Bool

theorem find_block (i : ℕ) : ∃ e, block e i := by
  have h : ∃ e, i < start (e+1) := ⟨i, smono.id_le (i+1)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  cases g : Nat.find h with
  | zero => exact Nat.zero_le _
  | succ e => exact le_of_not_gt (Nat.find_min h (m := e) (by omega))

noncomputable def atBlock (i : ℕ) := (find_block i).choose

theorem atBlock_mem (i : ℕ) : block (atBlock i) i := (find_block i).choose_spec

theorem atBlock_eq {e i : ℕ} (h : block e i) : atBlock i = e := unique (atBlock_mem i) h

def live (x : Stream) (e : ℕ) := ∃ j < width e, x (slot e j) = true
def marked (e i : ℕ) := ∃ j < width e, slot e j = i

noncomputable def pixel (x : Stream) (i : ℕ) : Pixel := by
  classical
  let e := atBlock i
  exact (if i < core e ∧ live x e then false else x i,
    decide (live x e ∧ ∃ j < width e, slot e j = i ∧ x (start e+j) = true))

theorem first {e i : ℕ} (h : block e i) (x : Stream) : (pixel x i).1 = x i ↔
    i < core e ∧ live x e → x i = false := by
  classical
  simp only [pixel, atBlock_eq h]
  split_ifs with u
  · exact ⟨fun h _ => h.symm, fun h => (h u).symm⟩
  · simp [u]

theorem face {e i : ℕ} (h : block e i) (x : Stream) :
    (pixel x i).1 = false ↔ (i < core e ∧ live x e) ∨ x i = false := by
  classical
  simp only [pixel, atBlock_eq h]
  split_ifs <;> simp_all

theorem place {e i : ℕ} (h : block e i) (x : Stream) :
    (pixel x i).2 = true ↔ (live x e ∧ ∃ j < width e, slot e j = i ∧ x (start e+j) = true) := by
  classical
  simp [pixel, atBlock_eq h]

theorem main_slot (x : Stream) {e j : ℕ} (hj : j < width e) :
    (pixel x (slot e j)).1 = x (slot e j) :=
  (first (slot_mem hj) x).2 fun h => False.elim ((slot_core e j).not_gt h.1)

theorem backup (x : Stream) {e j : ℕ} (hj : j < width e) (hx : live x e) :
    (pixel x (slot e j)).2 = x (start e+j) := by
  apply Bool.eq_iff_iff.mpr
  rw [place (slot_mem hj)]
  exact ⟨fun ⟨_,l,_,eq,h⟩ => (slot_unique eq) ▸ h, fun h => ⟨hx,j,hj,rfl,h⟩⟩

theorem dead {x : Stream} {e : ℕ} : ¬live x e ↔ ∀ j < width e, x (slot e j) = false := by
  simp [live]

theorem decoded {x y : Stream} {e i : ℕ} (hi : block e i)
    (h : ∀ j, block e j → pixel x j = pixel y j) : x i = y i := by
  have a : live x e ↔ live y e := by
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [← main_slot x hj, ← main_slot y hj, h _ (slot_mem hj)]
  by_cases u : i < core e ∧ live x e
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi.1
    have hh : j < width e := by have := u.1; unfold core at this; omega
    rw [hj,← backup x hh u.2,← backup y hh (a.mp u.2),h _ (slot_mem hh)]
  · rw [← (first hi x).2 (fun v => (u v).elim),
      ← (first hi y).2 (fun v => (u ⟨v.1,a.mpr v.2⟩).elim),h _ hi]

theorem depends {x y : Stream} {e i : ℕ} (hi : block e i)
    (h : ∀ j, block e j → x j = y j) : pixel x i = pixel y i := by
  have a : live x e ↔ live y e := by
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [h _ (slot_mem hj)]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    rw [← Bool.not_eq_false, ← Bool.not_eq_false,face hi,face hi,h _ hi,a]
  · apply Bool.eq_iff_iff.mpr
    rw [place hi,place hi,a]
    exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj =>
      and_congr_right fun _ => by rw [h _ (line_mem (prefix_clean hj))]

end Anticipation
