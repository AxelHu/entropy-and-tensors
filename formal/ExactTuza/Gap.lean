import ExactTuza.Expose
import ExactTuza.Events

/-! The simultaneous multiplicity of exposed coordinates is bounded by the number of live short sides. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def marks (s : Sys ι V a b) (R : Finset V) :=
  ∑ i ∈ s.I, ∑ x ∈ s.holes i, bit (s.exposed i x R)

lemma marks_live (s : Sys ι V a b) (R : Finset V) : s.marks R ≤ #(s.live R) := by
  rw [marks,live,← bit_sum]
  refine sum_le_sum fun i _ => ?_
  rw [bit_sum]
  by_cases hs : s.Q i ⊆ R
  · rw [bit_pos hs]
    have ht : #((s.holes i).filter (fun x => s.exposed i x R)) ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      exact singleton_injective (((mem_filter.mp hx).2.2.1).symm.trans
        (mem_filter.mp hy).2.2.1)
    exact_mod_cast ht
  rw [bit_neg hs,filter_false_of_mem (fun x _ h => hs fun _ he => h.1 (mem_insert_of_mem he))]
  simp

lemma marks_gap (s : Sys ι V a b) (R : Finset V) :
    s.marks R ≤ (b:ℝ)*(b+1)*(1-s.Z R) := by
  by_cases h : ∃ i ∈ s.I, ∃ x ∈ s.holes i, s.exposed i x R
  · obtain ⟨i,hi,x,hx,he⟩ := h
    have hb : (↑(#(s.live R)):ℝ) ≤ b := by exact_mod_cast he.live_card hi hx
    apply (s.marks_live R).trans (hb.trans _)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (he.gap hi hx)
  have hz : s.marks R = 0 := sum_eq_zero fun i hi => sum_eq_zero fun x hx =>
    bit_neg (fun he => h ⟨i,hi,x,hx,he⟩)
  rw [hz]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (s.Z_le R))

lemma paid (s : Sys ι V a b) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    avg p s.space s.marks ≤ (b:ℝ)*(b+1)*(1-s.W) := by
  have hh := avg_le (X:=s.space) hp (s.marks_gap)
  rw [avg_scale p _ _ (fun R => 1 - s.Z R),avg_sub p _ (fun _ => 1) s.Z,
    avg_const,s.avg_Z] at hh
  exact hh

end Sys

end ExactTuza
