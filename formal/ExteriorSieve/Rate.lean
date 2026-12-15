import ExteriorSieve.Budget

noncomputable section
namespace ExteriorSieve

variable {n r m h c g q T u L k : ℕ}


open Filter

lemma eventual_budget (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ c, m*r.choose (h+3) = r*c →
      Regime q (r+c) r m h c ∧
        majorant q r h ((r+c)/4096) ((r+c)/4) (target h (r+c) r m) *
          (q:ℝ)^((h+2)*(r+c)) ≤ (q:ℝ)^((debit h m+2)*r) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (front h q)
  filter_upwards [standard hq hm h, eventually_ge_atTop a,
    eventually_ge_atTop (4096*(2*(scale h q)^2))] with r hs hr hT c hc
  have s := hs c hc
  have z : 2*(scale h q)^2 ≤ (r+c)/4096 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr
      (by rw [mul_comm];exact hT.trans (Nat.le_add_right _ _))
  have w : front h q ≤ (q:ℝ)^r := by
    apply ha.le.trans
    exact_mod_cast hr.trans ((Nat.lt_two_pow_self (n := r)).le.trans (Nat.pow_le_pow_left hq r))
  refine ⟨s,?_⟩
  rw [←(coverage s).2,pow_add,←mul_assoc]
  apply (mul_le_mul_of_nonneg_right (majorant_budget s z)
    (show 0 ≤ (q:ℝ)^(debit h m*r) by positivity)).trans
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w (by positivity))
    (by positivity)).trans ?_
  rw [←pow_add,←pow_add,show r+r+debit h m*r = (debit h m+2)*r by ring]

open Module Finset
open scoped Classical

variable {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

/-- Sharp upper exponent on the entire configuration, uniformly in all bounded tests.
Set k=h+3 and n=r+c; the hypothesis is m C(r,k)=rc. -/
theorem eventual_upper (hm : 0 < finrank K W) (h : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ c : ℕ, finrank K W * r.choose (h+3) = r*c →
      ∀ {ι : Type} [Fintype ι] (F : ι ≃ Grass K (r+c) r)
        (f : Finset ι → ℝ), (∀ t, |f t| ≤ 1) →
        |avg (nullLaw W (fun i => (F i).val) (h+3)) f -
          avg (iid ι ((Nat.card K : ℝ)^(r*c))⁻¹) f| *
            (Nat.card K : ℝ)^((h+2)*(r+c)) ≤ (Nat.card K : ℝ)^((debit h (finrank K W)+2)*r) := by
  have hq : 2 ≤ Nat.card K := by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
  filter_upwards [eventual_budget hq hm h] with r hr c hc ι i F f hf
  obtain ⟨s,z⟩ := hr c hc
  have y := resonant_bound (W := W) F (resonate s) (cut_window s) (coverage s).1 f hf
  rw [price,mul_comm _ (finrank K W),hc] at y
  exact (mul_le_mul_of_nonneg_right y (by positivity)).trans z

end ExteriorSieve
end
