import DiagonalDimension.Backward

/-! The effect on the renormalized translation of replacing one block at fixed colors. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {l t n a M : ℕ}

namespace DIFS
variable (D : DIFS A I)

lemma P_cat (S : Finset I) (w : W A l × W A n) :
    D.P S (cat w) = D.P S w.1 / D.L w.2 + D.P S w.2 := by
  funext i
  simp only [P,L_cat,X_cat,Pi.div_apply,Pi.add_apply,Pi.mul_apply]
  field_simp [D.Lne]

lemma merge_colors (u : W A l) {x y : W A n} (z : W A a) (h : D.colors x = D.colors y) :
    D.colors (merge u x z) = D.colors (merge u y z) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [colors,replica,merge,cat]
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simpa [colors,replica,merge,cat] using congrFun h i
    · intro i
      simp [colors,replica,merge,cat]

lemma P_merge (S : Finset I) (u : W A l) {x y : W A n} (z : W A a)
    (h : D.colors y = D.colors x) :
    D.P S (merge u y z) = D.P S (merge u x z) + (D.P S y - D.P S x)/D.L z := by
  simp only [merge,P_cat,L_cat,D.L_colors h]
  funext i
  simp only [Pi.add_apply,Pi.div_apply,Pi.sub_apply]
  ring

def update (a n : ℕ) (x : W A t) (y : W A n) : W A t := fun j =>
  if h : j ∈ sites t a n then
    y ⟨j.val-(t-(n+a)),by have := (mem_filter.mp h).2; unfold clock at this;omega⟩
  else x j

lemma update_read (h : n+a ≤ t) (x z : W A t) :
    update a n x (D.block a n z) = refresh (sites t a n) x z := by
  funext i
  unfold update refresh
  split
  · rename_i hi
    have h0 := (mem_filter.mp hi).2
    unfold clock at h0
    rw [block,readBlock_at _ h]
    exact congrArg z (Fin.ext (by dsimp;omega))
  · rfl

include D in
lemma merge_update (u : W A l) (x y : W A n) (z : W A a) :
    update a n (merge u x z) y = merge u y z := by
  have h := D.update_read (by omega : n+a ≤ l+(n+a)) (merge u x z) (merge u y z)
  rw [refresh_mid D.fallback,block,readBlock_mid] at h
  exact h

lemma update_result (S : Finset I) (h : n+a ≤ t) (x : W A t) (y : W A n)
    (he : D.colors y = D.colors (D.block a n x)) :
    D.colors (update a n x y) = D.colors x ∧
    D.P S (update a n x y) = D.P S x + (D.P S y - D.P S (D.block a n x))/D.past x a := by
  obtain ⟨l,rfl⟩ : ∃ l, t = l+(n+a) := ⟨t-(n+a),by omega⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv l (n+a) (α:=A)).surjective x
  obtain ⟨⟨w,z⟩,rfl⟩ := (Fin.appendEquiv n a (α:=A)).surjective v
  change D.colors y = D.colors (D.block a n (merge u w z)) at he
  change D.colors (update a n (merge u w z) y) = D.colors (merge u w z) ∧
    D.P S (update a n (merge u w z) y) = D.P S (merge u w z) +
    (D.P S y - D.P S (D.block a n (merge u w z)))/D.past (merge u w z) a
  rw [block,readBlock_mid] at he
  rw [D.merge_update,past,block,readBlock_mid,block,readBlock_end]
  exact ⟨D.merge_colors u z he,D.P_merge S u z he⟩

end DIFS

end DiagonalDimension
