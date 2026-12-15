import AdditiveGrowth.Pencils

/-! Stability under small perturbations at one scale. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {E : Type*} [NormedAddCommGroup E] {S A B U : Finset E} {Y Z : Set E}
    {r s ε ρ : ℝ} {m : ℕ}

def closeTo (S : Finset E) (Y : Set E) (r : ℝ) :=
  ∀ x ∈ S, ∃ y ∈ Y, dist x y ≤ r

def avoids (Y : Set E) (m : ℕ) (ε : ℝ) :=
  ∀ y ∈ Y, ∀ v : E, v ≠ 0 → ∃ j ≤ m, ∀ y' ∈ Y, ε * ‖v‖ < dist (y + j • v) y'

lemma closeTo.trans (h : closeTo S B r) (h' : closeTo B Z s) :
    closeTo S Z (r+s) := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := h x hx
  obtain ⟨z,hz,hd'⟩ := h' y hy
  exact ⟨z,hz,(dist_triangle _ _ _).trans (add_le_add hd hd')⟩

lemma closeTo.weaken (h : closeTo A Y r) (hrs : r ≤ s) : closeTo A Y s := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := h x hx
  exact ⟨y,hy,hd.trans hrs⟩

lemma closeTo.add (h : closeTo S A r) (h' : closeTo U B s) :
    closeTo (S+U) (↑(A+B) : Set E) (r+s) := by
  intro x hx
  obtain ⟨x,hxx,y,hy,rfl⟩ := mem_add.mp hx
  obtain ⟨x',hx',hd⟩ := h x hxx
  obtain ⟨y',hy',hd'⟩ := h' y hy
  exact ⟨x'+y',mem_add.mpr ⟨x',hx',y',hy',rfl⟩,
    (dist_add_add_le _ _ _ _).trans (add_le_add hd hd')⟩

lemma closeTo.rejects (h : closeTo S Y r) (hY : avoids Y m ε)
    (he : 0 < ε) (hd : 4*r ≤ ε * ρ) : rejects S m (ε/2) ρ := by
  intro x hx v hv hp
  obtain ⟨y,hy,hdx⟩ := h x hx
  obtain ⟨j,hj,hh⟩ := hY y hy v hv
  refine ⟨j,hj,?_⟩
  intro x' hx'
  obtain ⟨y',hy',hdx'⟩ := h x' hx'
  have h₁ := dist_triangle (y+j•v) (x+j•v) y'
  rw [dist_add_right,dist_comm y x] at h₁
  linarith only [hdx,hdx',hd,hh y' hy',mul_le_mul_of_nonneg_left hp he.le,h₁,
    dist_triangle (x+j•v) x' y']

lemma separated.image {f : E → E} (hs : separated S r) (hr : 0 < r)
    (hf : ∀ x, dist (f x) x ≤ r/4) :
    separated (S.image f) (r/2) ∧ #(S.image f) = #S := by
  have hd (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) (h : x ≠ y) :
      r/2 ≤ dist (f x) (f y) := by
    have hh := hf x
    rw [dist_comm] at hh
    linarith only [hh,hf y,hs x hx y hy h,dist_triangle x (f x) y,
      dist_triangle (f x) (f y) y]
  constructor
  · intro a ha b hb hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact hd x hx y hy (ne_of_apply_ne _ hn)
  · refine card_image_iff.mpr ?_
    intro x hx y hy h
    by_contra! hn
    have hh := hd x hx y hy hn
    rw [h,dist_self] at hh
    linarith

end AdditiveGrowth
