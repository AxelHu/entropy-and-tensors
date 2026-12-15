import DiagonalDimension.Pool
import DiagonalDimension.Partitions

/-! A common shift controls all refinements of all independent copies. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

open RealOverlap

variable (J : Type*) [Fintype J] [DecidableEq J] (μ : Law Ω) (k : Ω → K)

def costAt (f : Ω → ℝ) (j : J) (a : ℝ) :=
  CE (iid J μ) (finer (replica J k) (familySum J f)) (fun x => decide (f (x j) ≤ a))

def diameterMean (f : Ω → ℝ) := mean μ (fun x => dispersion (post μ k x) f)

lemma costAt_paid (f : Ω → ℝ) (j : J) :
    Paid (costAt J μ k f j) (36 * (Fintype.card J:ℝ) * diameterMean μ k f) := by
  let g (x : J → Ω) := digitCost (fun i => post μ k (x i)) f j
  let B (x : J → Ω) := 36 * ∑ i, dispersion (post μ k (x i)) f
  have hg : ∀ x, Paid (g x) (B x) := fun x => ⟨fun _ => CE_nn _ _ _,digit_integral _ _ _⟩
  have he : costAt J μ k f j = fun t => mean (iid J μ) (fun x => g x t) := by
    funext a
    exact CE_replica _ _ _ _ _
  rw [he]
  refine (Paid.pool (iid J μ) hg).relax ?_
  simp only [B,mean_left,mean_sum,maps_at J μ _ (fun x => dispersion (post μ k x) f),
    sum_const,nsmul_eq_mul,card_univ,diameterMean,mul_assoc]
  exact le_rfl

variable {L : Type*} [Fintype L] (F : L → Ω → ℝ)

def digits (a : ℝ) (x : Ω) (l : L) := decide (F l x ≤ a)

lemma pooled_cut :
    ∃ a ∈ Set.Icc (0:ℝ) 1, (∑ j : J, ∑ l, costAt J μ k (F l) j a) ≤
      (Fintype.card J:ℝ) * (36 * (Fintype.card J:ℝ)) * ∑ l, diameterMean μ k (F l) := by
  have hh := Paid.sum univ (f:=fun j : J => fun t => ∑ l, costAt J μ k (F l) j t)
    (B:=fun _ => ∑ l, 36 * (Fintype.card J:ℝ) * diameterMean μ k (F l)) (fun j _ =>
     Paid.sum univ (f:=fun l => costAt J μ k (F l) j)
      (B:=fun l => 36 * (Fintype.card J:ℝ) * diameterMean μ k (F l))
      (fun l _ => costAt_paid J μ k (F l) j))
  rw [sum_const,nsmul_eq_mul,card_univ,←mul_sum,←mul_assoc] at hh
  exact hh.shift

theorem one_refinement (T : (J → Ω) → X)
    (he : ∀ x y, replica J k x = replica J k y → T x = T y →
      ∀ l, familySum J (F l) x = familySum J (F l) y) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, CE (iid J μ) (finer (replica J k) T) (replica J (digits F a)) ≤
      (Fintype.card J:ℝ) * (36 * (Fintype.card J:ℝ)) * ∑ l, diameterMean μ k (F l) := by
  obtain ⟨a,ha,h⟩ := pooled_cut J μ k F
  refine ⟨a,ha,(CE_family _ _ _).trans ((sum_le_sum fun j _ => ?_).trans h)⟩
  exact (CE_family _ _ _).trans (sum_le_sum fun l _ =>
    CE_coarse _ _ (finer (replica J k) (familySum J (F l))) _
      (fun x y e => Prod.ext (Prod.mk.inj e).1 (he _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2 l)))

end DiagonalDimension
