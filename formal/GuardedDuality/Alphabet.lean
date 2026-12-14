import GuardedDuality.Channel

/-! # Uniform finite sources and the alphabet bound -/
namespace GuardedDuality.Channel
open SecretForcing
open scoped Classical
noncomputable section

variable {Ω α A B K : Type} [Fintype Ω] {k : ℕ}

private lemma one_label (u : Law Ω) (ξ : α → Ω → B) (i : α) (f : Ω → A)
    (h : ∀ x y, f x = f y → ξ i x = ξ i y) (a : A) :
    (∑ x, if f x = a then u.p x / u.mass ξ {i} x else 0) ≤ 1 := by
  by_cases w : ∃ x, f x = a
  · obtain ⟨y,rfl⟩ := w
    rw [← div_self (u.live ξ {i} y).ne']
    conv_rhs => lhs; unfold Law.mass
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : f x = f y
    · have hm : matchOn ξ {i} y x := by
        intro j hj
        rw [Set.mem_singleton_iff.mp hj]
        exact h _ _ hx.symm
      rw [if_pos hx,if_pos hm,u.invariant ξ hm]
    · rw [if_neg hx]
      split
      · exact (div_pos (u.pos x) (u.live _ _ _)).le
      · simp
  · push Not at w
    simp [w]

lemma capacity (u : Law Ω) (ξ : α → Ω → B) (i : α) (f : Ω → A) [Fintype A]
    (h : ∀ x y, f x = f y → ξ i x = ξ i y) {q : ℝ} (hq : 0 < q)
    (cap : (Fintype.card A : ℝ) ≤ q ^ k) : u.H ξ {i} ≤ k * Real.log q := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun a _ => one_label u ξ i f h a)
  rw [Finset.sum_comm] at b
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at b
  have e (x : Ω) : u.p x * -Real.log (u.mass ξ {i} x) - u.p x * (k * Real.log q) ≤
      (u.p x / u.mass ξ {i} x) / q ^ k - u.p x := by
    have p := u.live ξ {i} x
    have z := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos p (pow_pos hq k)))) (u.pos x).le
    rw [Real.log_inv,Real.log_mul p.ne' (pow_pos hq k).ne',Real.log_pow,
        mul_sub,mul_one,← div_eq_mul_inv,← div_div] at z
    linarith only [z]
  have j := Finset.sum_le_sum (s := Finset.univ) (fun x _ => e x)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div,
      u.total,one_mul] at j
  have c := (div_le_one (pow_pos hq k)).mpr (b.trans cap)
  unfold Law.H
  linarith only [j,c]

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  p := fun _ => (Fintype.card Ω : ℝ)⁻¹
  pos := fun _ => by positivity
  total := by
    have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
    simp [h]

variable [Fintype K] [Nontrivial K] [Nonempty Ω]

lemma field_many (K : Type) [Fintype K] [Nontrivial K] :
    1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card

def rank (f : Shares α K Ω) : Rank α where
  h := fun S => (uniform (K × Ω)).H (letter f) S / Real.log (Fintype.card K)
  empty := by simp
  mono := by
    intro S T h
    exact div_le_div_of_nonneg_right ((uniform _).increasing (letter f) h)
      (Real.log_pos (field_many K)).le
  submod := by
    intro S T
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right ((uniform _).submod (letter f) S T)
      (Real.log_pos (field_many K)).le

theorem budget {f : Shares α K Ω} {i : α} (h : Pay (Fintype.card K) k (f i)) :
    (rank f).h {i} ≤ k := by
  obtain ⟨A,_,g,c,b⟩ := h
  apply (div_le_iff₀ (Real.log_pos (field_many K))).mpr
  refine capacity (uniform _) (letter f) i g ?_ (by positivity) (by exact_mod_cast c)
  · intro x y e
    exact (matching f {i} x y).mpr
      (by intro j hj; rw [Set.mem_singleton_iff.mp hj]; exact b x y e) i rfl

end
end GuardedDuality.Channel
