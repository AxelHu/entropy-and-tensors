import DigitTPP.Align

/-! Uniqueness after all three frames have aligned. -/
namespace DigitTPP
variable {r : ℕ} {q : ℤ} {x x' y y' z z' : Word r}
variable {c : Cyc r → ℤ}

lemma matched (h : Good q x x' y y' z z') (t : Cyc r) (k : ℤ) (hk : Small k)
    (e : t = 1 → k = 0) :
    (-q < digit1 x x' z z' t t t + k ∧ digit1 x x' z z' t t t + k < q) ∧
    (-q < digit2 x x' y y' t t t ∧ digit2 x x' y y' t t t < q) ∧
    (-q < digit3 y y' z z' t t t ∧ digit3 y y' z z' t t t < q) := by
  unfold digit1 digit2 digit3 single special
  by_cases a : t = 1
  · simp only [e a,a,if_true]
    have := h.a; have := h.b; have := h.d; have := h.e; have := h.f; have := h.k
    unfold Legal at *
    omega
  · simp only [if_neg a]
    have := h.a.2.2 _ a; have := h.b.2.2 _ a; have := h.d.2.2 _ a
    have := h.e.2.2 _ a; have := h.f.2.2 _ a; have := h.k.2.2 _ a
    unfold Small at hk
    omega

lemma clean (h : Good q x x' y y' z z') (s : Stride q x x' y y' z z' 1 1 c)
    (t : Cyc r) (hc : t = 1 → c t = 0) :
    c (t*jump r) = 0 ∧ digit1 x x' z z' t t t + c t = 0 ∧
      digit2 x x' y y' t t t = 0 ∧ digit3 y y' z z' t t t = 0 := by
  have hq : 0 < q := lt_of_lt_of_le (by decide) h.big
  obtain ⟨a,i,j,_,_,e,f,g⟩ := s t
  simp only [inv_one,one_mul] at e f g
  obtain ⟨u,v,w⟩ := matched h t (c t) a hc
  obtain ⟨m,rfl⟩ := zero_out hq u.1 u.2 e
  obtain ⟨n,rfl⟩ := zero_out hq (by simpa using v.1) (by simpa using v.2) f
  obtain ⟨p,l⟩ := zero_out hq (by simpa using w.1) (by simpa using w.2) g
  exact ⟨l,m,by simpa using n,by simpa using p⟩

theorem decode (hr : 1 < r) (h : Good q x x' y y' z z')
    (s : Stride q x x' y y' z z' 1 1 c) : x = x' ∧ y = y' ∧ z = z' := by
  have first : c 1 = 0 := by
    simpa only [inv_mul_cancel] using
      (clean h s (jump r)⁻¹ (fun e => (inv_ne_one.mpr (jump_ne hr) e).elim)).1
  have zero (t : Cyc r) : c t = 0 := by
    simpa only [inv_mul_cancel_right] using
      (clean h s (t*(jump r)⁻¹) (fun e => by rw [e,first])).1
  have allDigits (t : Cyc r) : x t = x' t ∧ y t = y' t ∧ z t = z' t := by
    have u := (clean h s t (fun _ => zero _)).2
    by_cases a : t = 1
    · simp only [digit1,digit2,digit3,zero,special,single,if_pos a] at u; omega
    · simp only [digit1,digit2,digit3,zero,special,single,if_neg a] at u; omega
  exact ⟨funext fun t => (allDigits t).1,funext fun t => (allDigits t).2.1,
    funext fun t => (allDigits t).2.2⟩

end DigitTPP
