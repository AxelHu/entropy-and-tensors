import PolynomialSpectrum.Variance

/-! Coarse prediction from finitely many directional derivatives. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {N : ℕ} [NeZero N] {X : Type} [AddCommGroup X] [Fintype X]

lemma separate {T : Type} [Fintype T] (f : T → ℂ) (hf : Function.Injective f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, x ≠ y → ε ≤ ‖f x - f y‖ := by
  by_cases h : ∃ w : T × T, w.1 ≠ w.2
  · let s := (Finset.univ : Finset (T × T)).filter (fun w => w.1 ≠ w.2)
    obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image s
      (fun w => ‖f w.1 - f w.2‖) (by simpa [Finset.Nonempty,s] using h)
    have hn := (Finset.mem_filter.mp hw).2
    exact ⟨_,norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne hn)),fun x y hxy =>
      hmin (x,y) (by simp [s,hxy])⟩
  exact ⟨1,zero_lt_one,fun x y hxy => (h ⟨(x,y),hxy⟩).elim⟩

lemma decode {k : ℕ} (χ : AddChar (ZMod N) ℂ) (μ : ℂ) :
    ∃ g : (Fin k → ZMod N) → ZMod N, ∀ x a,
      ‖μ‖ * ‖χ (-a) - χ (-(g x))‖ ≤
      2 * ‖∑ j, χ (x j) - μ * χ (-a)‖ := by
  choose g _ hg using fun x : Fin k → ZMod N =>
    Finset.exists_min_image Finset.univ
      (fun a : ZMod N => ‖(∑ j, χ (x j)) - μ * χ (-a)‖) Finset.univ_nonempty
  refine ⟨g,fun x a => ?_⟩
  rw [←norm_mul,mul_sub]
  have ht := dist_triangle (μ * χ (-a)) (∑ j, χ (x j)) (μ * χ (-(g x)))
  simp only [dist_eq_norm] at ht
  refine ht.trans ?_
  rw [norm_sub_rev (μ * χ (-a))]
  exact (add_le_add le_rfl (hg x a (Finset.mem_univ _))).trans (by rw [two_mul])

lemma coarse {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) (N : ℕ) [NeZero N] :
    ∃ k : ℕ, ∀ (X : Type) [AddCommGroup X] [Fintype X] (f : X → ZMod N),
      δ ≤ bias ZMod.stdAddChar f →
      ∃ (t : Fin k → X) (g : (Fin k → ZMod N) → ZMod N),
        (𝔼 x, if f x = g (fun j => diff f (t j) x) then (0 : ℝ) else 1) ≤ ε := by
  let χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  obtain ⟨ρ,hρ,hsep⟩ := separate χ ZMod.injective_stdAddChar
  obtain ⟨k,hk⟩ := exists_nat_gt (16 / ((δ * ρ)^2 * ε))
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  refine ⟨k,?_⟩
  intro X _ _ f hδ
  let μ := mean χ f
  change δ ≤ ‖μ‖ at hδ
  let F (h x : X) := χ (f (x+h)) - μ
  have hb (h x : X) : ‖F h x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [AddChar.norm_apply]
    have h := law_le f χ
    change ‖μ‖ ≤ 1 at h
    linarith
  have hz (x : X) : (𝔼 h, F h x) = 0 := by
    unfold F
    rw [Finset.expect_sub_distrib,Fintype.expect_const,sub_eq_zero]
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  obtain ⟨t,ht⟩ := sampler F hz hb k
  obtain ⟨g,hg⟩ := decode (k:=k) χ ((k:ℂ) * μ)
  refine ⟨t,g,?_⟩
  let v (x : X) (j : Fin k) := diff f (t j) x
  have h (x : X) :
      (k * (δ*ρ))^2 * (if f x = g (v x) then (0:ℝ) else 1) ≤
      4 * ‖∑ j, F (t j) x‖^2 := by
    split
    · rw [mul_zero];positivity
    next hne =>
      have hv := hg (v x) (f x)
      rw [norm_mul,Complex.norm_natCast] at hv
      have h₁ : ‖(∑ j, χ (v x j)) - (k:ℂ)*μ*χ (-(f x))‖ = ‖∑ j, F (t j) x‖ := by
        rw [←one_mul ‖∑ j, F (t j) x‖,←AddChar.norm_apply χ (-(f x)),←norm_mul]
        simp only [F,v,diff,sub_eq_add_neg,AddChar.map_add_eq_mul,Finset.sum_add_distrib,
          Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [mul_add,Finset.mul_sum]
        simp [mul_comm,mul_assoc]
      rw [h₁] at hv
      have h₂ : (k:ℝ)*(δ*ρ) ≤ 2 * ‖∑ j, F (t j) x‖ := by
        rw [←mul_assoc]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hδ hk'.le)
          (hsep _ _ (show -(f x) ≠ -(g (v x)) by simpa using hne)) hρ.le (by positivity)).trans hv
      rw [mul_one]
      nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (k:ℝ)*(δ*ρ))
        (by positivity : 0 ≤ 2 * ‖∑ j, F (t j) x‖) |>.mpr h₂]
  have hsum := Finset.expect_le_expect (s:=Finset.univ) (fun x _ => h x)
  rw [←Finset.mul_expect,←Finset.mul_expect] at hsum
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)*(δ*ρ))^2)
  refine hsum.trans ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans ?_)
  have hbound := (div_lt_iff₀ (by positivity : 0 < (δ * ρ)^2 * ε)).mp hk
  nlinarith [mul_lt_mul_of_pos_left hbound hk']

end PolynomialSpectrum
