import DiagonalDimension.Chain

/-! Description lengths on supports and conditional fibres. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable (μ : Law Ω) (f : Ω → X)

theorem H_support (S : Finset X) (ha : ∀ x, 0 < μ.p x → f x ∈ S)
    {A : ℝ} (hp : 0 < A) (hc : (S.card:ℝ) ≤ A) : μ.H f ≤ Real.log A := by
  let w z := if z ∈ S then A⁻¹ else 0
  have hn z : 0 ≤ w z := by unfold w; split <;> positivity
  have h x (hx : 0 < μ.p x) : 0 < w (f x) := by
    unfold w
    rw [if_pos (ha x hx)]
    positivity
  have hs : (∑ z ∈ univ.image f, w z) ≤ 1 := by
    unfold w
    rw [←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,
      ←div_eq_mul_inv,div_le_iff₀ hp,one_mul]
    exact le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) hc
  refine (kraft μ f w hn h hs).trans_eq ?_
  rw [←mean_const μ (Real.log A)]
  exact mean_eq μ fun x hx => by simp only [w,if_pos (ha x hx),Real.log_inv,neg_neg]

theorem CE_support (k : Ω → K) {A : Ω → ℝ} (hp : ∀ x, 0 < μ.p x → 0 < A x)
    (hc : ∀ x, 0 < μ.p x → ∃ S : Finset X, (S.card:ℝ) ≤ A x ∧
      ∀ y, 0 < μ.p y → k y = k x → f y ∈ S) :
    CE μ k f ≤ mean μ (fun x => Real.log (A x)) := by
  rw [CE_eq]
  refine mean_le μ fun x hx => ?_
  obtain ⟨S,hS,h⟩ := hc x hx
  exact H_support _ _ S (fun y hy => (h y ((post_pos μ k hx).mp hy).1)
    ((post_pos μ k hx).mp hy).2) (hp x hx) hS

theorem CE_cover (k : Ω → K) {A : ℝ} (hp : 0 < A)
    (hc : ∀ x, 0 < μ.p x → ∃ S : Finset X, (S.card:ℝ) ≤ A ∧
      ∀ y, 0 < μ.p y → k y = k x → f y ∈ S) : CE μ k f ≤ Real.log A := by
  simpa using CE_support μ f k (A := fun _ => A) (fun _ _ => hp) hc

lemma CE_upper (k : Ω → K) (g : Ω → Y) {r : ℝ} (h : CE μ g f ≤ r) :
    CE μ k f ≤ CE μ k g + r := by
  have hh := CE_coarse μ (finer k g) g f (fun _ _ h => (Prod.mk.inj h).2)
  exact le_trans (CE_mono μ k f (finer g f) (fun _ _ _ h => (Prod.mk.inj h).2))
    (by rw [CE_chain]; exact add_le_add_right (hh.trans h) _)

lemma CE_upper' (k : Ω → K) (g : Ω → Y) {r : ℝ} (h : CE μ (finer k g) f ≤ r) :
    CE μ k f ≤ CE μ k g + r := by
  exact le_trans (CE_mono μ k f (finer g f) (fun _ _ _ h => (Prod.mk.inj h).2))
    (by rw [CE_chain]; exact add_le_add_right h _)

lemma CE_lower (k : Ω → K) (g : Ω → Y) :
    CE μ g f ≤ CE μ k f + CE μ g k := by
  simpa only [add_comm] using CE_upper μ f g k (le_refl _)

lemma CE_side (k : Ω → K) (g : Ω → Y) :
    CE μ g f ≤ CE μ k f + μ.H k :=
  (CE_lower μ f k g).trans (add_le_add_right (CE_le _ _ _) _)

end DiagonalDimension
