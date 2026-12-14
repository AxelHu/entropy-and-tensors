import DigitTPP.Stride

/-! Every nonconstant triple of frames forces an impossible isolated digit. -/
namespace DigitTPP
variable {r : ℕ} {q : ℤ} {x x' y y' z z' : Word r}
variable {a b : Cyc r} {c : Cyc r → ℤ}

lemma jump_ne (hr : 1 < r) : jump r ≠ 1 := by
  intro e
  have h : (1 : ZMod r) = 0 := e
  have d := (ZMod.natCast_eq_zero_iff _ _).mp
    (show ((1:ℕ) : ZMod r) = 0 by simpa using h)
  have := Nat.le_of_dvd (by decide) d
  omega

lemma before_x (hr : 1 < r) (h : Good q x x' y y' z z')
    (s : Stride q x x' y y' z z' a 1 c) : 0 ≤ c a := by
  let t := a * (jump r)⁻¹
  have v : a⁻¹*t ≠ 1 := by simp [t,jump_ne hr]
  obtain ⟨_,i,j,hi,hj,_,e₂,e₃⟩ := s t
  have hq := h.big
  rw [show t*jump r = a from inv_mul_cancel_right _ _] at e₃
  apply nonneg_out (by omega) _ e₃
  by_cases u : t = 1
  · have l : 0 ≤ j := by
      apply nonneg_out (by omega) _ e₂
      simp only [digit2,inv_one,one_mul,special,single,if_neg v,if_pos u]
      have := h.a.1
      have k := h.d.2.2 _ v
      rw [u] at k ⊢
      unfold Small at hi
      omega
    simp only [digit3,inv_one,one_mul,special,single,if_neg v,if_pos u]
    have := h.e.2.1
    rw [u]
    omega
  · simp only [digit3,inv_one,one_mul,special,single,if_neg v,if_neg u]
    have := h.f.2.2 _ u
    have := h.k.2.2 _ u
    unfold Small at hj
    omega

theorem align (hr : 1 < r) (h : Good q x x' y y' z z')
    (s : Stride q x x' y y' z z' a b c) : a = 1 ∧ b = 1 := by
  have hq := h.big
  by_cases ha : a = 1
  · refine ⟨ha,?_⟩
    by_contra hb
    subst a
    obtain ⟨hc,i,j,hi,_,e₁,e₂,_⟩ := s b
    simp only [digit1,digit2,inv_one,one_mul,inv_mul_cancel,single,special,
      if_neg hb, if_true] at e₁ e₂
    have l : 0 ≤ i := by
      apply nonneg_out (by omega) _ e₁
      have := h.a.2.2 _ hb
      have := h.b.2.2 _ hb
      have := h.f.1
      unfold Small at hc
      omega
    exact no_singleton (h.d.2.2 _ hb) l hi (by simpa using e₂)
  · exfalso
    by_cases hb : b = 1
    · subst b
      obtain ⟨hc,i,_,_,_,e₁,_⟩ := s a
      exact no_singleton (c':=i) (h.a.2.2 _ ha) (before_x hr h s) hc
        (by simpa [digit1,special,single,ha] using e₁)
    · obtain ⟨_,i,j,hi,hj,_,e₂,e₃⟩ := s 1
      have v := inv_ne_one.mpr ha
      have w := inv_ne_one.mpr hb
      simp only [digit2,digit3,mul_one,special,single,if_neg v,if_neg w,
        if_true] at e₂ e₃
      have l : 0 ≤ j := by
        apply nonneg_out (by omega) _ e₂
        have := h.a.1
        have := h.d.2.2 _ v
        have := h.e.2.2 _ w
        unfold Small at hi
        omega
      exact no_singleton (c':=c (1*jump r)) (h.f.2.2 _ w) l hj (by simpa using e₃)

end DigitTPP
