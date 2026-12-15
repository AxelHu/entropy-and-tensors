import ExactTuza.Price

/-! Keep only long rows without changing their two sets; the removed rows use at most half the budget allocated to their original weight. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

variable {v M : ℝ}

def kept (s : Sys ι V a b) (m : ℕ) : Sys ι V a b where
  I := s.I.filter fun i => 16*m ≤ #(s.B i)
  B := s.B
  Q := s.Q
  cross := ⟨fun _ hi => disj (mem_filter.mp hi).1,fun _ hi _ hj =>
    cross_at (mem_filter.mp hi).1 (mem_filter.mp hj).1⟩
  lim := fun i hi => s.lim i (mem_filter.mp hi).1
  width := fun i hi => s.width i (mem_filter.mp hi).1

def shorts (s : Sys ι V a b) (m : ℕ) := s.I.filter fun i => ¬16*m ≤ #(s.B i)

lemma kept_long (s : Sys ι V a b) (m : ℕ) : (s.kept m).Long m :=
  fun _ hi => (mem_filter.mp hi).2

lemma parts (s : Sys ι V a b) (m : ℕ) (f : ι → ℝ) :
    (∑ i ∈ (s.kept m).I, f i) + (∑ i ∈ s.shorts m, f i) = ∑ i ∈ s.I, f i :=
  sum_filter_add_sum_filter_not s.I _ f

lemma part_cover (s : Sys ι V a b) (m : ℕ) :
    #s.Y ≤ #(s.kept m).Y + #(s.shorts m)*b := by
  have hs : s.Y ⊆ (s.kept m).Y ∪ (s.shorts m).biUnion s.Q := by
    intro y hy
    obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hy
    by_cases he : 16*m ≤ #(s.B i)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,hq⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,hq⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (ToleranceClocks.support_bound
      (fun i hi => s.width_le i (mem_filter.mp hi).1)) _))

lemma short_weight (s : Sys ι V a b) (m : ℕ) :
    (∑ i ∈ s.shorts m, s.weight i) ≤ 1-(s.kept m).W :=
  le_sub_iff_add_le'.mpr ((s.parts m s.weight).le.trans s.W_le)

lemma short_count (h : Ready a b m L) (hi : i ∈ s.shorts m) :
    (#(s.B i)+b).choose b ≤ (17*m)^b := by
  have := (mem_filter.mp hi).2
  have := h.bm
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) b)

lemma short_unit (h : Ready a b m L) (hv : -(a:ℝ) ≤ 4*v) (hc : Ceiling a b v M)
    (hi : i ∈ s.shorts m) :
    (a:ℝ)- #(s.B i)+v+b ≤ M/2*s.weight i := by
  have hx : (↑((#(s.B i)+b).choose b):ℝ) ≤ (17*m)^b := by exact_mod_cast short_count h hi
  have hh := (mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ 2*((a:ℝ)+b+v) by
    linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) a])).trans
    (hc.trial h hv)
  have he := mul_le_mul_of_nonneg_right hh (mass_nonneg #(s.B i) b)
  rw [mul_assoc (2*_ : ℝ),cost_unit,mul_one] at he
  unfold weight
  linarith [Nat.cast_nonneg (α:=ℝ) #(s.B i)]

end Sys

end ExactTuza
