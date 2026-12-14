import CommutingGraph.Tones

/-! Fourier projection away from characters trivial on a subgroup. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {D K N : Subgroup H} {x : H}

lemma sum_silent (χ : Tone D) (hn : N ≤ D) :
    ∑ y ∈ cells N, note χ y = if N ≤ silent χ then (size N:ℂ) else 0 := by
  split
  · next h =>
    rw [Finset.sum_congr rfl (g:=fun _ => (1:ℂ)) fun y hy =>
      (h (cells_mem.mp hy)).2]
    simp [size]
  next h =>
    obtain ⟨y,hy,hr⟩ := SetLike.not_le_iff_exists.mp h
    exact sum_drops N _ hy (mt (silent_iff χ (hn hy)).mpr hr) fun z hz =>
      note_mul χ (hn hy) (hn hz)

lemma note_shift (χ : Tone D) (hn : N ≤ D) (hx : x ∈ D) :
    (∑ y ∈ cells N, note χ (x*y)) / (size N:ℂ) =
      if N ≤ silent χ then note χ x else 0 := by
  have he : ∑ y ∈ cells N, note χ (x*y) = note χ x * ∑ y ∈ cells N, note χ y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => note_mul χ hx (hn (cells_mem.mp hy))
  rw [he,sum_silent χ hn]
  split
  · exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (size_pos N).ne')
  simp

variable [IsMulCommutative D]

lemma shifted_mean (hn : N ≤ D) (hx : x ∈ D) :
    (𝔼 χ : Tone D, if N ≤ silent χ then note χ x else 0) =
      if x ∈ N then (size N : ℂ)⁻¹ else 0 := by
  simp only [←note_shift _ hn hx,←Finset.expect_div,Finset.expect_sum_comm]
  have he (y : H) (hy : y ∈ cells N) :
      (𝔼 χ : Tone D, note χ (x*y)) = if y = x⁻¹ then (1:ℂ) else 0 := by
    rw [note_mean (D.mul_mem hx (hn (cells_mem.mp hy)))]
    simp only [← inv_eq_iff_mul_eq_one,eq_comm (a:=y)]
  rw [Finset.sum_congr rfl he,Finset.sum_ite_eq']
  by_cases h : x ∈ N <;> simp [h]

theorem projection (hn : N ≤ D) (hx : x ∈ D) :
    (errorAt N x : ℂ) = 𝔼 χ : Tone D, (if N ≤ silent χ then 0 else note χ x) := by
  have hr (χ : Tone D) : (if N ≤ silent χ then 0 else note χ x) =
      note χ x - if N ≤ silent χ then note χ x else 0 := by split <;> simp
  simp only [hr,Finset.expect_sub_distrib,shifted_mean hn hx,note_mean hx]
  by_cases h : x ∈ N <;> by_cases e : x = 1 <;> simp [errorAt,h,e]

end CommutingGraph
