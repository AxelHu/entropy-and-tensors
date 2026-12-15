import ExactTuza.Weighted

/-! A price below zero is allowed. Rows too large compared with the effective price pay for their entire short side, with a linear margin. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

variable {u : ℕ} {v M : ℝ}

def trim (s : Sys ι V a b) (u : ℕ) : Sys ι V u b where
  I := s.I.filter fun i => #(s.B i) ≤ u
  B := s.B
  Q := s.Q
  cross := ⟨fun _ hi => disj (mem_filter.mp hi).1,fun _ hi _ hj =>
    cross_at (mem_filter.mp hi).1 (mem_filter.mp hj).1⟩
  lim := fun _ hi => (mem_filter.mp hi).2
  width := fun i hi => s.width i (mem_filter.mp hi).1

def removed (s : Sys ι V a b) (u : ℕ) := s.I.filter fun i => ¬ #(s.B i) ≤ u

lemma trim_cover (s : Sys ι V a b) (u : ℕ) :
    #s.Y ≤ #(s.trim u).Y + #(s.removed u)*b := by
  have hs : s.Y ⊆ (s.trim u).Y ∪ (s.removed u).biUnion s.Q := by
    intro y hy
    obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hy
    by_cases he : #(s.B i) ≤ u
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,hq⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,hq⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (ToleranceClocks.support_bound
      (fun i hi => s.width_le i (mem_filter.mp hi).1)) _))

lemma trim_payment (s : Sys ι V a b) (h : Ready u b m L)
    (hw : u=a ∨ 4*((a:ℝ)+v) < 3*(u+1)) :
    s.capacity v + #(s.removed u) * ((u:ℝ)/8) ≤
      (s.trim u).capacity (↑a+v-u) := by
  have hc : (#s.Y:ℝ) ≤ #(s.trim u).Y + #(s.removed u)*(b:ℝ) := by
    exact_mod_cast s.trim_cover u
  have he : (s.trim u).share (↑a+v-u) = s.share v := by
    funext i
    change (u:ℝ)- #(s.B i)+(a+v-u) = (a:ℝ)- #(s.B i)+v
    ring
  have hp : (∑ i ∈ (s.trim u).I, s.share v i) +
      (∑ i ∈ s.removed u, s.share v i) = ∑ i ∈ s.I, s.share v i :=
    sum_filter_add_sum_filter_not s.I (fun i => #(s.B i) ≤ u) _
  have hh : (∑ i ∈ s.removed u, s.share v i) ≤ #(s.removed u) * (-(b:ℝ)-u/8) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    rcases hw with rfl|hw
    · exact (hn (s.lim i hi)).elim
    have hl : (u:ℝ)+1 ≤ #(s.B i) := by exact_mod_cast not_le.mp hn
    have hb : (256:ℝ)*b ≤ u := by exact_mod_cast h.ab
    unfold share
    linarith [Nat.cast_nonneg (α:=ℝ) b]
  unfold capacity
  rw [he]
  linarith

lemma trim_full (h0 : #(s.removed u) = 0) : (s.trim u).I = s.I := by
  refine filter_true_of_mem fun i hi => by_contra fun he => ?_
  exact (card_pos.mpr (show (s.removed u).Nonempty from
    ⟨i,mem_filter.mpr ⟨hi,he⟩⟩)).ne' h0

end Sys

end ExactTuza
