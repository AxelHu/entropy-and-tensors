import DiagonalDimension.Word

/-! A decreasing family of active coordinate sets, its durations and total cost. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I : Type*} {n : ℕ}

abbrev Mask (I : Type*) (n : ℕ) := Fin n → Finset I

def onTime (S : Mask I n) (i : I) := univ.filter fun j => i ∈ S j

def duration (S : Mask I n) (i : I) : ℝ := (onTime S i).card

lemma duration_le (S : Mask I n) (i : I) : duration S i ≤ n := by
  unfold duration
  exact Nat.cast_le.mpr (by simpa using card_le_univ (onTime S i))

def countdown [Fintype I] (k : I → ℕ) : Mask I n :=
  fun j => univ.filter fun i => j.val < k i

variable [Fintype I]

lemma countdown_anti (k : I → ℕ) : Antitone (countdown (n:=n) k) := by
  intro j l hj i hi
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt hj (mem_filter.mp hi).2⟩

lemma countdown_duration (k : I → ℕ) (i : I) (hi : k i ≤ n) :
    duration (countdown (n:=n) k) i = k i := by
  have e : (univ.filter fun j : Fin n => j.val < k i) = onTime (countdown k) i := by
    ext; simp [onTime,countdown]
  have he : (range n).filter (· < k i) = range (k i) := by ext; simp;omega
  rw [duration,←e,←sum_boole,Fin.sum_univ_eq_sum_range (fun j => if j < k i then (1:ℝ) else 0)]
  simp [he]

lemma mask_sum (S : Mask I n) (f : I → ℝ) :
    ∑ j, ∑ i ∈ S j, f i = ∑ i, duration S i * f i := by
  have he (j) : ∑ i ∈ S j, f i = ∑ i : I, if i ∈ S j then f i else 0 := by
    rw [←sum_filter]; simp
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

end DiagonalDimension
