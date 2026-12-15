import CriticalSlices.Loads

/-! A two-rate converse. It uses a positive weight independent of the word length. -/
noncomputable section
namespace FixedSlices.Grid
open Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
variable {Ω I J Q : Type*} [Fintype Ω] (k : Ω → I) (g : Ω → J) (q : Ω → Q)
    (L : Ω → ℝ) (b : ℝ)

lemma charge (μ : Law Ω) (l : Ω → ℝ) {a u θ : ℝ}
    (hL : ∀ x, 0 ≤ L x) (hθ : 0 < θ) (he : θ*b ≤ u)
    (hkg : ∀ y z, k y = k z → q y = q z → g y = g z)
    (ht : ∀ x y, k x = k y → L x = L y)
    (hc : ∀ x (s : Finset Ω), (∀ y ∈ s, k y = k x) → Set.InjOn q ↑s →
      (s.card:ℝ) ≤ Real.exp (a*L x))
    (hs : ∀ x (s : Finset Ω), (∀ y ∈ s, k y = k x ∧ sparse k g q L b y = true) →
      Set.InjOn q ↑s → (s.card:ℝ) ≤ Real.exp ((a-u)*L x)) :
    CE μ l q + θ*CE μ l g ≤ (a+θ*(a-b))*mean μ L + (1+θ)*(μ.H k + Real.log 2) := by
  let f := sparse k g q L b
  let j := finer k f
  let Q₁ x := (if f x then a-θ*b else a)*L x
  let Q₂ x := (if f x then a else a-b)*L x
  have left : CE μ j q ≤ mean μ Q₁ := by
    refine Buckets.by_card _ _ _ _ ?_
    intro x s hy hi
    have hh (y) (h : y ∈ s) : k y = k x ∧ f y = f x := Prod.mk.inj (hy _ h)
    unfold Q₁
    split
    next e =>
      refine (hs x s (fun y h => ⟨(hh _ h).1, (hh _ h).2.trans e⟩) hi).trans ?_
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) (hL x))
    next => exact hc x s (fun y h => (hh _ h).1) hi
  have right : CE μ j g ≤ mean μ Q₂ := by
    refine Buckets.by_card _ _ _ _ ?_
    intro x s hy hi
    have hh (y) (h : y ∈ s) : k y = k x ∧ f y = f x := Prod.mk.inj (hy _ h)
    unfold Q₂
    split
    next =>
      apply hc x s (fun y h => (hh _ h).1)
      intro y hy z hz e
      exact hi hy hz (hkg y z ((hh _ hy).1.trans (hh _ hz).1.symm) e)
    next e =>
      exact dense k g q L b hkg ht hc x s
        (fun y h => ⟨(hh _ h).1,(hh _ h).2.trans ((Bool.not_eq_true _).mp e)⟩) hi
  have hsum : mean μ Q₁ + θ*mean μ Q₂ = (a+θ*(a-b))*mean μ L := by
    simp only [mean,mul_sum,←sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    unfold Q₁ Q₂
    split <;> ring
  have hf : μ.H f ≤ Real.log 2 := by simpa using μ.H_code f f (fun _ _ e => e)
  have hj : μ.H j ≤ μ.H k + Real.log 2 := (H_pair_le μ k f).trans (add_le_add le_rfl hf)
  linarith only [hsum,hj,left,CE_side μ q j l,mul_le_mul_of_nonneg_left hj hθ.le,
    mul_le_mul_of_nonneg_left right hθ.le,mul_le_mul_of_nonneg_left (CE_side μ g j l) hθ.le]

end FixedSlices.Grid
