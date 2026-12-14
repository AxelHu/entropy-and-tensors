import BiasSpectrum.Derivatives
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! A positive accumulation point propagates to arbitrary finite ordinal
multiples under products. A scalar argument moves the next zero to a
positive point. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped Ordinal

variable {C : Set ℝ} {a b : Rank} {r s : ℝ}

lemma product_stage (hm : ∀ r ∈ C, ∀ s ∈ C, r*s ∈ C)
    (hr : r ∈ stage C a) (hs : s ∈ stage C b) (hr' : r ≠ 0) (hs' : s ≠ 0) :
    r*s ∈ stage C (a+b) := by
  let U := {x : ℝ | x ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have ht : s ∈ stage (U ∩ C) b := stage_neighborhood hu Subset.rfl b ⟨hs',hs⟩
  have h : MapsTo (fun x => r*x) (U ∩ C) (stage C a) := by
    rintro y ⟨hy,hy'⟩
    have hf : Continuous (fun z : ℝ => z*y) := continuous_id.mul continuous_const
    have hi : Function.Injective (fun z : ℝ => z*y) := mul_left_injective₀ hy
    have hj : (fun z : ℝ => z*y) '' C ⊆ C := by
      rintro _ ⟨z,hz,rfl⟩
      exact hm _ hz _ hy'
    exact stage_mono hj a (stage_image hf hi a (mem_image_of_mem _ hr))
  exact stage_shift (continuous_const.mul continuous_id) (mul_right_injective₀ hr') h b ht

lemma power_stage (hm : ∀ r ∈ C, ∀ s ∈ C, r*s ∈ C) (h₁ : 1 ∈ C)
    (hr : r ∈ stage C a) (hr' : r ≠ 0) (n : ℕ) :
    r^n ∈ stage C (a*n) := by
  induction n with
  | zero => simpa using h₁
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add_one]
    exact product_stage hm ih hr (pow_ne_zero _ hr') hr'

lemma zero_stage (hc : IsClosed C) (hm : ∀ r ∈ C, ∀ s ∈ C, r*s ∈ C) (h₁ : 1 ∈ C)
    {d : Rank} (hr : r ∈ stage C (ω^d)) (hr₀ : 0 < r) (hr₁ : r < 1) :
    (0:ℝ) ∈ stage C (ω^(Order.succ d)) := by
  have he := power_stage hm h₁ hr hr₀.ne'
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁
  apply mem_stage.mpr
  refine ⟨hc.mem_of_tendsto ht (Eventually.of_forall fun n => stage_subset _ _ (he n)),?_⟩
  intro b hb
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0_opow_succ.mp hb
  apply accPt_iff_nhds.mpr
  intro V hv
  obtain ⟨m,hv',hm'⟩ := ((ht.eventually hv).and (eventually_ge_atTop n)).exists
  have hle : ω^d * (n:Rank) ≤ ω^d * (m:Rank) :=
    mul_le_mul_right (show (n:Rank) ≤ m by exact_mod_cast hm') _
  exact ⟨r^m,⟨hv',stage_anti (hn.le.trans hle) (he m)⟩,pow_ne_zero _ hr₀.ne'⟩

/-- k = d+2; r = 1/p. -/
theorem prime_tower (S : ℕ → Set ℝ)
    (hc : ∀ d, IsClosed (S d)) (hm : ∀ d, ∀ x ∈ S d, ∀ y ∈ S d, x*y ∈ S d)
    (h₁ : ∀ d, 1 ∈ S d) (hr₀ : 0 < r) (hr₁ : r < 1) (hr : r ∈ S 0)
    (hf : ∀ d, ∀ x ∈ S d, r+(1-r)*x ∈ S (d+1)) (d : ℕ) :
    (0:ℝ) ∈ stage (S d) (ω^(d:Rank)) := by
  induction d with
  | zero =>
    have he := power_stage (hm 0) (h₁ 0) (a:=0) (r:=r)
      (by simpa using hr) hr₀.ne'
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁
    rw [Nat.cast_zero, Ordinal.opow_zero, show (1:Rank) = Order.succ 0 by rw [Order.succ_eq_add_one,zero_add], stage_succ (hc 0), stage_zero]
    apply accPt_iff_nhds.mpr
    intro V hv
    obtain ⟨m,hv'⟩ := (ht.eventually hv).exists
    exact ⟨r^m,⟨hv',stage_subset _ _ (he m)⟩,pow_ne_zero _ hr₀.ne'⟩
  | succ d ih =>
    have h₀ : 1-r ≠ 0 := (sub_pos.mpr hr₁).ne'
    have hmap : MapsTo (fun x => r+(1-r)*x) (S d) (stage (S (d+1)) 0) := by
      rw [stage_zero]; exact fun _ hx => hf _ _ hx
    have hi : Function.Injective (fun x : ℝ => r+(1-r)*x) := by
      intro x y h
      exact mul_left_cancel₀ h₀ (add_left_cancel h)
    have ha := stage_shift (f:=fun x : ℝ => r+(1-r)*x) (continuous_const.add (continuous_const.mul continuous_id)) hi
      hmap _ ih
    simp only [zero_add,mul_zero,add_zero] at ha
    rw [Nat.cast_succ,←Order.succ_eq_add_one]
    exact zero_stage (hc _) (hm _) (h₁ _) ha hr₀ hr₁

#print axioms prime_tower

end
end BiasSpectrum
