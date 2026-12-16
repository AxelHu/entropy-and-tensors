import Staircase.Heights

/-! Two triangular contractions and the trapping square. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

noncomputable section
abbrev E := ℝ × ℝ

/-- The affine letter. -/
def F (z : E) : E := (r*z.1, 1-b+b*z.2)

/-- The second letter carries a small shear. -/
def G (z : E) : E := (1-b+b*z.1-r^2*stair z.2, r*z.2)

def square : Set E := {z | (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1)}

lemma origin_mem : ((0,1):E) ∈ square := by norm_num [square]

lemma square_compact : IsCompact square := by
  exact (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))

lemma F_bound {x : E} (hx : x ∈ square) :
    (0 ≤ (F x).1 ∧ (F x).1 ≤ r) ∧ (1/2 ≤ (F x).2 ∧ (F x).2 ≤ 1) := by
  rcases hx with ⟨⟨hp,hq⟩,⟨hs,ht⟩⟩
  dsimp [F,b,r]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma G_bound {x : E} (hx : x ∈ square) :
    (1/2 ≤ (G x).1 ∧ (G x).1 ≤ 1) ∧ (0 ≤ (G x).2 ∧ (G x).2 ≤ r) := by
  rcases hx with ⟨⟨hp,hq⟩,⟨hs,ht⟩⟩
  have hi := stair_upper hs ht
  have lo := stair_nn hs
  dsimp [G,b,r]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma F_maps : Set.MapsTo F square square := by
  intro x hx
  obtain ⟨⟨hp,hq⟩,⟨hs,ht⟩⟩ := F_bound hx
  exact ⟨⟨hp,hq.trans r_lt.le⟩,⟨by linarith,ht⟩⟩

lemma G_maps : Set.MapsTo G square square := by
  intro x hx
  obtain ⟨⟨hp,hq⟩,⟨hs,ht⟩⟩ := G_bound hx
  exact ⟨⟨by linarith,hq⟩,⟨hs,ht.trans r_lt.le⟩⟩

lemma square_gap {x y : E} (hx : x ∈ square) (hy : y ∈ square) :
    1/4 ≤ (G y).1 - (F x).1 := by
  have := (F_bound hx).1.2
  unfold r at this
  linarith [(G_bound hy).1.1]
end

end Staircase
