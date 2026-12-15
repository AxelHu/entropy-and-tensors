import DiagonalDimension.Carry

/-! Coordinatewise integer carries under a finite sum. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I A : Type*} [Fintype I]

lemma carry_many (x : ℝ) (f : A → ℝ) (s : Finset A) :
    ⌊x⌋ + (∑ i ∈ s, ⌊f i⌋) ≤ ⌊x + ∑ i ∈ s, f i⌋ ∧
    ⌊x + ∑ i ∈ s, f i⌋ ≤ ⌊x⌋ + (∑ i ∈ s, ⌊f i⌋) + s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,card_insert_of_notMem ha,add_comm (f a), ←add_assoc x]
    have hh := carry (x + ∑ i ∈ s, f i) (f a)
    omega

lemma carry_box (x : I → ℝ) (f : A → I → ℝ) (s : Finset A) :
    tag (x + ∑ i ∈ s, f i) ∈
      box (tag x + ∑ i ∈ s, tag (f i)) (fun _ => s.card + 1) := by
  apply in_box
  intro i
  simp only [tag,Pi.add_apply,sum_apply]
  have hh := carry_many (x i) (fun a => f a i) s
  omega

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

lemma carry_budget (f : Ω → I → ℝ) (g : Ω → A → I → ℝ) (s : Finset A) :
    μ.H (fun x => tag (f x + ∑ i ∈ s, g x i)) ≤
    μ.H (fun x => tag (f x) + ∑ i ∈ s, tag (g x i)) + fee I (s.card+1) := by
  refine H_from _ _ _ (box_fee μ _ _ (by omega) fun x _ => ?_)
  exact ⟨_,fun y _ he => he ▸ (carry_box (f y) (g y) s)⟩

end DiagonalDimension
