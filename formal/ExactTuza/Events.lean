import ExactTuza.Average

/-! Real-valued indicators for finite first-moment and union estimates. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

def bit (P : Prop) : ℝ := if P then 1 else 0

lemma bit_pos {P : Prop} (h : P) : bit P = 1 := if_pos h
lemma bit_neg {P : Prop} (h : ¬ P) : bit P = 0 := if_neg h
lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num

variable {V ι : Type} {I : Finset ι} {i : ι} {A : ι → Prop}

lemma bit_sum (I : Finset ι) (A : ι → Prop) [DecidablePred A] :
    ∑ i ∈ I, bit (A i) = (#(I.filter A) : ℝ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : A i
  · rw [bit_pos h,if_pos h]
  rw [bit_neg h,if_neg h]

lemma bit_hit (hi : i ∈ I) (h : A i) : 1 ≤ ∑ j ∈ I, bit (A j) := by
  simpa [bit_pos h] using single_le_sum (f:=fun j => bit (A j))
    (fun _ _ => bit_nonneg _) hi

variable [DecidableEq V] {X T : Finset V} {p : ℝ}

lemma avg_bit (ht : T ⊆ X) : avg p X (fun R => bit (T ⊆ R)) = p^#T := by
  have he : (fun R => bit (T ⊆ R)) = fun R => if T ⊆ R then 1 else (0:ℝ) := by
    funext R
    by_cases h : T ⊆ R
    · rw [bit_pos h,if_pos h]
    rw [bit_neg h,if_neg h]
  rw [he,avg_contain ht]

lemma avg_hits (U : ι → Finset V) (I : Finset ι) (hu : ∀ i ∈ I, U i ⊆ X) :
    avg p X (fun R => ∑ i ∈ I, bit (U i ⊆ R)) = ∑ i ∈ I, p^#(U i) := by
  rw [avg_sum I (fun i R => bit (U i ⊆ R))]
  exact sum_congr rfl fun _ hi => avg_bit (hu _ hi)

end ExactTuza
