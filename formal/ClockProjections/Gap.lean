import ClockProjections.Rows

/-! An empty radial annulus separates a pair; diagonal defects control all crossing entries. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

def Separates (S : Finset ι) (a b : ι) : Prop := a ∈ S ∧ b ∉ S

def Spaced (S : Finset ι) (D : Row ι) (P : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, 1 ≤ P^2 * ‖D i - D j‖

lemma spaced_cut {D : Row ι} {a b : ι} {P : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ P) (hp : 0 ≤ P) (hgap : 1 ≤ P * ‖D a - D b‖) :
    ∃ S : Finset ι, Separates S a b ∧ Spaced S D P := by
  let r (i : ι) := P^2 * ‖D i - D a‖
  have hr (i : ι) : 0 ≤ r i := by unfold r; positivity
  let f (i : ι) := ⌊r i⌋₊
  have ha : f a = 0 := by simp [f,r]
  have hb : Fintype.card ι ≤ f b := by
    apply Nat.le_floor
    refine hc.trans ?_
    unfold r
    rw [norm_sub_rev, sq, mul_assoc]
    exact le_mul_of_one_le_right hp hgap
  obtain ⟨m,hm,hmiss⟩ := exists_mem_notMem_of_card_lt_card
    (show #(univ.image f) < #(range (Fintype.card ι + 1)) from by
      rw [card_range]
      exact (card_image_le.trans_eq card_univ).trans_lt (Nat.lt_succ_self _))
  have ne (i : ι) : f i ≠ m := fun e => hmiss (mem_image.mpr ⟨i,mem_univ _,e⟩)
  rw [mem_range] at hm
  refine ⟨univ.filter (fun i => f i < m),?_,?_⟩
  · simp only [Separates, mem_filter,mem_univ,true_and,not_lt]
    exact ⟨by have := ne a;omega,by omega⟩
  intro i hi j hj
  simp only [mem_filter,mem_univ,true_and,not_lt] at hi hj
  have h₁ : r i < m := (Nat.lt_floor_add_one (r i)).trans_le
    (by exact_mod_cast (show f i + 1 ≤ m by omega))
  have h₂ : (m:ℝ)+1 ≤ r j := by
    have : m+1 ≤ f j := by have := ne j; omega
    exact (show (m:ℝ)+1 ≤ (f j:ℝ) by exact_mod_cast this).trans (Nat.floor_le (hr j))
  have h₃ : r j - r i ≤ P^2 * ‖D i - D j‖ := by
    unfold r
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg P)
    have hh := norm_sub_norm_le (D j - D a) (D i - D a)
    rwa [sub_sub_sub_cancel_right, norm_sub_rev (D j) (D i)] at hh
  linarith only [h₁,h₂,h₃]

omit [Fintype ι] in
lemma Spaced.control {B : Frame ι} {D : Row ι} {S : Finset ι} {τ P : ℝ}
    (h : Spaced S D P) (ht : 0 ≤ τ) (hw : ∀ i, Small (defect B D i) τ) :
    ∀ i, Small (cross B S i) (P^2 * τ) := by
  intro i j
  have aux (hg : 1 ≤ P^2 * ‖D i - D j‖) : ‖B i j‖ ≤ P^2 * τ := by
    calc
      _ ≤ ‖B i j‖ * (P^2 * ‖D i - D j‖) :=
          le_mul_of_one_le_right (norm_nonneg _) hg
      _ = P^2 * ‖defect B D i j‖ := by rw [defect,norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw i j) (sq_nonneg P)
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simpa [cross,hi,hj] using mul_nonneg (sq_nonneg P) ht
  · simpa [cross,hi,hj] using aux (h i hi j hj)
  · simpa [cross,hi,hj] using aux (by rw [norm_sub_rev];exact h j hj i hi)
  · simpa [cross,hi,hj] using mul_nonneg (sq_nonneg P) ht

end ClockProjections
