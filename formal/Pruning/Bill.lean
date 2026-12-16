import Pruning.Width

/-! The first overfull cell above a marked point, evaluated on shrinking supports. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

noncomputable section

def bill (k : ℕ) : List (X → I) → (X → ℝ) → X → Finset X
  | [], _, _ => ∅
  | d :: ds, μ, x =>
    if #(alive (weights d μ)) ≤ k then
      (bill k ds (cut d μ (d x)) x).filter fun y => d y = d x
    else univ

def due (k : ℕ) (D : List (X → I)) (μ : X → ℝ) (x : X) :=
  mass μ (bill k D μ x)

theorem due_zero {k : ℕ} {μ : X → ℝ} (x : X) : due k ([] : List (X → I)) μ x = 0 := by
  simp [due,bill,mass]

theorem due_bad {k : ℕ} {d : X → I} {μ : X → ℝ}
    (h : ¬ #(alive (weights d μ)) ≤ k) (ds : List (X → I)) (x : X) :
    due k (d::ds) μ x = mass μ univ := by simp [due,bill,h]

theorem due_ok {k : ℕ} {d : X → I} {μ : X → ℝ}
    (h : #(alive (weights d μ)) ≤ k) (ds : List (X → I)) (x : X) :
    due k (d::ds) μ x = due k ds (cut d μ (d x)) x := by
  simp only [due,bill,h,if_true,mass,sum_filter,cut]

omit [Fintype I] [Fintype X] in
theorem trim {μ ν : X → ℝ} (h : Good μ ν) (d : X → I) (i : I) :
    Good (cut d μ i) (cut d ν i) := by
  intro x
  refine ⟨cut_pos (fun y => (h y).1) i x,?_⟩
  by_cases e : d x = i
  · simpa only [cut,e,if_true] using (h x).2
  · simp [cut,e]

theorem root_mono {μ ν : X → ℝ} (hp : ∀ x, 0 ≤ μ x) (h : Good μ ν) (d : X → I) :
    #(alive (weights d ν)) ≤ #(alive (weights d μ)) := by
  refine card_le_card ?_
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,weights_mono d hp h (mem_filter.mp hi).2⟩

theorem bill_mono {μ ν : X → ℝ} (hp : ∀ x, 0 ≤ μ x) (h : Good μ ν)
    (k : ℕ) (D : List (X → I)) (x : X) :
    bill k D ν x ⊆ bill k D μ x := by
  induction D generalizing μ ν with
  | nil => exact Subset.rfl
  | cons d ds ih =>
    by_cases e : #(alive (weights d μ)) ≤ k
    · simp only [bill,e,(root_mono hp h d).trans e,if_true]
      exact filter_subset_filter _ (ih (cut_pos hp _) (trim h _ _))
    simp [bill,e]

theorem due_le {μ ν : X → ℝ} (hp : ∀ x, 0 ≤ μ x) (h : Good μ ν)
    (k : ℕ) (D : List (X → I)) (x : X) :
    due k D ν x ≤ mass ν (bill k D μ x) := by
  exact sum_le_sum_of_subset_of_nonneg (bill_mono hp h k D x) (fun i _ _ => (h i).1)

theorem due_scaled {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x)
    {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (D : List (X → I)) (x : X) :
    due k D (fun y => c * μ y) x ≤ c * due k D μ x := by
  refine (due_le hp (ν:=fun y => c * μ y) (fun i => ⟨mul_nonneg hc (hp i),
      fun hi => by simp [hi]⟩) k D x).trans_eq ?_
  simp only [due,mass,mul_sum]
end

end Pruning
