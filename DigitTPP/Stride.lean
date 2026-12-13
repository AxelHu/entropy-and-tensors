import DigitTPP.Digits

/-! Exact per-digit implications of a collision. -/
namespace DigitTPP
variable {r : ℕ} [NeZero r] {q : ℤ} {x x' y y' z z' : Word r}
variable {c c' d : ℤ}

lemma nonneg_out (hq : 0 < q) (h : -q < d+c) (e : d+c=q*c') : 0 ≤ c' := by
  have a : -1 < c' := by
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [h,e]
  omega

lemma zero_out (hq : 0 < q) (l : -q < d+c) (u : d+c < q) (e : d+c=q*c') :
    d+c = 0 ∧ c'=0 := by
  have a := nonneg_out hq l e
  have b : c' < 1 := by
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [u,e]
  have hc : c'=0 := by omega
  exact ⟨by simp [hc] at e; exact e,hc⟩

lemma no_singleton (h : 1 ≤ d ∧ d ≤ q-2) (l : 0 ≤ c) (u : Small c) (e : d+c=q*c') :
    False := by
  unfold Small at u
  have := zero_out (by omega) (by omega) (by omega) e
  omega

def Stride (q : ℤ) (x x' y y' z z' : Word r) (a b : Cyc r) (c : Cyc r → ℤ) :=
  ∀ t, Small (c t) ∧ ∃ i j, Small i ∧ Small j ∧
    digit1 x x' z z' t (a⁻¹*t) (b⁻¹*t) + c t = q*i ∧
    digit2 x x' y y' t (a⁻¹*t) (b⁻¹*t) + i = q*j ∧
    digit3 y y' z z' t (a⁻¹*t) (b⁻¹*t) + j = q*c (t*jump r)

theorem stride {n : ℕ} (h : Good n x x' y y' z z') (a b : Cyc r)
    (hq : 1 < n^3)
    (e : enc hq (fun t => val n x x' y y' z z' t (a⁻¹*t) (b⁻¹*t)) = 0) :
    ∃ c, Stride n x x' y y' z z' a b c := by
  have hn : 1 < (n:ℤ) := lt_of_lt_of_le (by decide) h.big
  obtain ⟨k,hk⟩ := carries hq _ e
  have bound (t : Cyc r) : Box ((n^3:ℕ):ℤ)
      (val n x x' y y' z z' t (a⁻¹*t) (b⁻¹*t)) := by
    rw [Nat.cast_pow]
    obtain ⟨f,g,l⟩ := h.box t (a⁻¹*t) (b⁻¹*t)
    exact packed hn f g l
  have u := bounded_carry (show 1 < ((n^3:ℕ):ℤ) by exact_mod_cast hq) bound hk
  refine ⟨k,fun t => ⟨u t,?_⟩⟩
  obtain ⟨f,g,_⟩ := h.box t (a⁻¹*t) (b⁻¹*t)
  exact unpack hn f g (u t) (by rw [← Nat.cast_pow];exact hk t)

end DigitTPP
