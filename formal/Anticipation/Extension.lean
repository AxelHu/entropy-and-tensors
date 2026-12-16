import Anticipation.Labels

/-! Changing all ordinary bits in a window while preserving the preceding observation. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

noncomputable def free (a b : ℕ) := Ico a b \ exceptions a b

theorem free_iff {a b i : ℕ} : i ∈ free a b ↔ i ∈ Ico a b ∧ i ∉ exceptions a b :=
  mem_sdiff

theorem free_count (a b : ℕ) : b-a-cost (b-a) ≤ (free a b).card := by
  rw [free,card_sdiff_of_subset (show exceptions a b ⊆ Ico a b from inter_subset_left), Nat.card_Ico]
  exact Nat.sub_le_sub_left (outcard a b) _

noncomputable def patch (a b : ℕ) (x : Stream) (z : Labels (free a b)) (i : ℕ) : Bool := by
  classical
  let e := atBlock i
  exact if hi : i ∈ free a b then z ⟨i,hi⟩ else
    if fringe a b e ∧ a ≤ core e then
      if marked e i then false else (pixel x i).1
    else x i

variable {a b : ℕ} {x : Stream} {z : Labels (free a b)}

theorem patch_bit (x : Stream) (z : Labels (free a b)) (i : free a b) :
    patch a b x z i = z i := by simp only [patch,dif_pos i.property]

theorem patch_slot (x : Stream) (z : Labels (free a b)) {e : ℕ} (f : fringe a b e)
    {j : ℕ} (hj : j < width e) :
    patch a b x z (slot e j) = if a ≤ core e then false else x (slot e j) := by
  classical
  have hm : marked e (slot e j) := ⟨j,hj,rfl⟩
  have hn : slot e j ∉ free a b := fun h =>
    (free_iff.mp h).2 (exceptional f (free_iff.mp h).1 hm)
  simp [patch,hn,atBlock_eq (slot_mem hj),hm,f]

theorem patch_same (x : Stream) (z : Labels (free a b)) : Same (patch a b x z) x a := by
  classical
  intro i hi
  let e := atBlock i
  have h : block e i := atBlock_mem i
  have hn (j : ℕ) (hj : j < a) : j ∉ free a b :=
    fun g => hj.not_ge (mem_Ico.mp (free_iff.mp g).1).1
  by_cases f : fringe a b e
  · by_cases u : a ≤ core e
    · have dm : ¬live (patch a b x z) e :=
        dead.mpr (fun j hj => (patch_slot x z f hj).trans (if_pos u))
      have pm : ¬marked e i := by
        rintro ⟨j,_,eq⟩
        exact (hi.trans_le u).not_ge (eq ▸ slot_core e j)
      apply Prod.ext
      · rw [(first h _).2 (fun g => (dm g.2).elim)]
        simp only [patch,dif_neg (hn i hi),if_pos (show fringe a b (atBlock i) ∧ a ≤ core (atBlock i)
          from ⟨f,u⟩),if_neg (show ¬marked (atBlock i) i from pm)]
      · apply Bool.eq_iff_iff.mpr
        rw [place h,place h]
        constructor <;> rintro ⟨_,j,hj,eq,_⟩ <;> exact (pm ⟨j,hj,eq⟩).elim
    · have same (j : ℕ) (hj : block e j) (q : j < a) : patch a b x z j = x j := by
        simp [patch,hn j q,atBlock_eq hj,u]
      have hl : live (patch a b x z) e ↔ live x e := by
        apply exists_congr; intro j
        apply and_congr_right; intro hj
        rw [patch_slot x z f hj,if_neg u]
      apply Prod.ext
      · apply Bool.eq_iff_iff.mpr
        rw [← Bool.not_eq_false,← Bool.not_eq_false,face h,face h,hl,same _ h hi]
      · apply Bool.eq_iff_iff.mpr
        rw [place h,place h,hl]
        exact and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj =>
          and_congr_right fun _ => by
            rw [same _ (line_mem (prefix_clean hj)) ((prefix_clean hj).2.trans (not_le.mp u))]
  · have he : start (e+1) ≤ a := by
      by_contra hu
      exact f (.inl (atBlock_eq (e:=e) (i:=a)
        ⟨(h.1.trans hi.le),not_le.mp hu⟩).symm)
    exact depends h (fun j hj => by simp [patch,hn j (hj.2.trans_le he),atBlock_eq hj,f])

theorem patch_main (x : Stream) (z : Labels (free a b)) {i : ℕ} (hi : i ∈ free a b)
    (f : fringe a b (atBlock i)) : (pixel (patch a b x z) i).1 = z ⟨i,hi⟩ := by
  refine Eq.trans ((first (atBlock_mem i) _).2 ?_) (patch_bit x z ⟨i,hi⟩)
  rintro ⟨hu,hv⟩
  have h : a ≤ core (atBlock i) := (mem_Ico.mp (free_iff.mp hi).1).1.trans hu.le
  exact ((dead.mpr (fun j hj => (patch_slot x z f hj).trans (if_pos h))) hv).elim

theorem cylinders_lower (a b : ℕ) (x : Stream) :
    ∃ S : Finset Stream, S.card = 2 ^ (free a b).card ∧
      (∀ y ∈ S, Same y x a) ∧ Apart S b := by
  apply label_pack (free a b) b (fun y => Same y x a) (patch a b x) (patch_same _)
  intro u v h
  funext i
  have g := (free_iff.mp i.property).1
  by_cases f : fringe a b (atBlock i)
  · exact (patch_main x u i.property f).symm.trans
      ((congrArg Prod.fst (h i (mem_Ico.mp g).2)).trans (patch_main x v i.property f))
  · exact (patch_bit x u i).symm.trans
      ((decoded (atBlock_mem i) (fun j hj =>
        h j (mem_Ico.mp (inside f (atBlock_mem i) g j hj)).2)).trans (patch_bit x v i))

end Anticipation
