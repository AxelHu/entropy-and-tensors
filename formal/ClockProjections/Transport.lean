import ClockProjections.Branch

/-! Quantitative finite version of prediction transport. Return scales need not agree between coordinate pairs. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {T : Type*} {x : T → Row ι} {a b : ι} {Ω A : Finset T}
    {B : Frame ι} {J : Finset ι} {U : Finset (Row ι)}
    {D : ℕ → Finset (Row ι)} {m : ℕ → ℕ} {P Q δ : ℝ} {n : ℕ}

lemma descend
    (hq : 2 ≤ Q) (hc : (Fintype.card ι : ℝ) ≤ Q)
    (hx : ∀ t ∈ Ω, Small (x t) Q) (ha : ∀ t ∈ Ω, 1 ≤ Q * ‖x t a‖)
    (hU : ∀ u ∈ U, Small u Q)
    (hd : 0 ≤ δ)
    (hD : ∀ j < n, ∀ d ∈ D j, Small d Q)
    (hm : ∀ j < n, MissBound x a b Q (D j) Ω (m j))
    (hΩ : A ⊆ Ω) (hbad : ∀ t ∈ A, ¬ Split a b U δ (3/Q) (x t))
    (hp : Q ≤ P) (hδ : ceiling P n ^ 8 * δ ≤ 1)
    (hf : Free B J) (hJ : J.card ≤ n)
    (hB : ∀ i, Small (B i) P) (h : ∀ t ∈ A, Predicts B (x t) P δ) :
    A.card ≤ loss U D m n := by
  induction n generalizing A J B P with
  | zero =>
    rw [loss, Nat.le_zero]
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro t ht
    have h₁ := (ha t (hΩ ht)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    exact empty_impossible (hq.trans hp) (h t ht) (by simpa [ceiling] using hδ) hf hJ h₁
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have hp' := hq.trans hp
    have hp₁ : 1 ≤ P := by linarith only [hp']
    have hq' : 0 < Q := by linarith only [hq]
    rw [loss]
    refine branch hp' hp hd (ceiling_tight hp₁ hd hδ) (hc.trans hp)
      (div_le_div_of_nonneg_left (by norm_num) hq' hp)
      (fun u hu => (hU u hu).mono hp) (fun d hh => (hD n hn d hh).mono hp)
      (fun t ht => (hx t (hΩ ht)).mono hp) hbad hΩ (hm n hn) hf hB h ?_
    intro A' hA' j hj B' hf' hB' h'
    rw [ceiling_step] at hδ
    exact ih (fun k hk => hD k (hk.trans hn)) (fun k hk => hm k (hk.trans hn))
      (Subset.trans hA' hΩ) (fun t ht => hbad t (hA' ht))
      (hp.trans (le_self_pow₀ hp₁ (by decide))) hδ hf'
      (by rw [card_erase_of_mem hj]; omega) hB' h'

def standard (i j : ι) : ℂ := if j = i then 1 else 0

lemma standard_exact (x : Row ι) (hd : 0 ≤ δ) (hq : 0 ≤ Q) :
    Predicts standard x Q δ := by
  intro i
  simpa [error,fit,evalR,standard,ite_mul] using mul_nonneg hq hd

theorem finite_transport
    (hq : 2 ≤ Q) (hc : (Fintype.card ι : ℝ) ≤ Q)
    (hx : ∀ t ∈ Ω, Small (x t) Q) (ha : ∀ t ∈ Ω, 1 ≤ Q * ‖x t a‖)
    (hU : ∀ u ∈ U, Small u Q) (hd : 0 ≤ δ)
    (hD : ∀ j < Fintype.card ι, ∀ d ∈ D j, Small d Q)
    (hm : ∀ j < Fintype.card ι, MissBound x a b Q (D j) Ω (m j))
    (hδ : ceiling Q (Fintype.card ι) ^ 8 * δ ≤ 1) :
    (Ω.filter (fun t => ¬ Split a b U δ (3/Q) (x t))).card ≤ loss U D m (Fintype.card ι) := by
  have hq' : 0 ≤ Q := by linarith only [hq]
  refine descend hq hc hx ha hU hd hD hm (filter_subset _ _)
    (fun t ht => (mem_filter.mp ht).2) le_rfl hδ
    (B:=standard) (J:=univ) ?_ card_univ.le ?_ (fun t _ => standard_exact _ hd hq')
  · intro i j hj
    exact (hj (mem_univ _)).elim
  intro i j
  by_cases hj : j = i
  · simpa only [standard, if_pos hj, norm_one] using (show 1 ≤ Q by linarith only [hq])
  simpa only [standard, if_neg hj, norm_zero] using hq'

end ClockProjections
