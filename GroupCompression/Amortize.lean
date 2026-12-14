import GroupCompression.Convolve

/-! A uniformly bounded potential couples the two input speeds and the output cost. -/
noncomputable section
namespace GroupCompression
variable {L M N I : Type*} [Lattice L] [Lattice M] [Lattice N] [Finite I] [Nonempty I]
  {a z : L} {b y : M} {c w : N} {f : L → M → N}
  {l : Scale L} {m : Scale M} {s : Scale N} {t : ℝ}
  {X : I → L} {Y : I → M} {r u : ℝ}

def budget (l : Scale L) (m : Scale M) (s : Scale N) (t : ℝ)
    (F : Flag z a) (G : Flag y b) (H : Flag w c) : ℝ :=
  (s.w c - s.w w) * (-Real.log (F.charge l a t) - Real.log (G.charge m b t))
    + Real.log t * H.area s 1

lemma budget_bound [Finite L] [Finite M] (l : Scale L) (m : Scale M) (s : Scale N)
    (ht : 0 < t) (hu : t < 1) (hz : z < a) (hy : y < b) (hw : w < c) (top : f a b = c) :
    ∃ B, ∀ (F : Flag z a) (G : Flag y b) (H : Flag w c), Covers f F G H →
      budget l m s t F G H ≤ B := by
  obtain ⟨d,hd,ed⟩ := l.gap hz
  obtain ⟨e,he,ee⟩ := m.gap hy
  refine ⟨(s.w c - s.w w) * (-Real.log ((1-t)*d) - Real.log ((1-t)*e)),?_⟩
  intro F G H cv
  obtain ⟨j,hj,ej⟩ := F.advance l hz ht hu hd ed
  obtain ⟨k,hk,ek⟩ := G.advance m hy ht hu he ee
  have ha := H.pay_min s (cv.start top hj hk) hw
  rw [Nat.cast_add] at ha
  have hp := mul_le_mul_of_nonneg_left (add_le_add ej ek) (sub_nonneg.mpr (s.strict hw).le)
  have hg := mul_le_mul_of_nonpos_left ha (Real.log_neg ht hu).le
  unfold budget
  linarith

lemma budget_step (l : Scale L) (m : Scale M) (s : Scale N)
    (ht : 0 < t) (hu : t < 1) (hz : z < a) (hy : y < b) (hw : w < c)
    (hf : Pairing f) (top : f a b = c) (bot : f z y = w)
    (hx : Wide l z a X r) (hY : Wide m y b Y u)
    (F : Flag z a) (G : Flag y b) (H : Flag w c) :
    ∃ i, budget l m s t F G H + ((1-t)*((r+u)*(s.w c - s.w w)) +
      Real.log t * ((s.w c - s.w w) + avg (fun i => s.w (f (X i) (Y i)) - s.w w))) ≤
      budget l m s t (F.add (X i)) (G.add (Y i)) ((H.add (f (X i) (Y i))).add c) := by
  let P := fun i => budget l m s t (F.add (X i)) (G.add (Y i)) ((H.add (f (X i) (Y i))).add c)
  obtain ⟨i,hi⟩ := avg_exists P
  refine ⟨i,le_trans ?_ hi⟩
  have he (j : I) : w ≤ f (X j) (Y j) := bot.symm.le.trans (hf.mono (hx.1 j).1 (hY.1 j).1)
  have hu' (j : I) : f (X j) (Y j) ≤ c := (hf.mono (hx.1 j).2 (hY.1 j).2).trans_eq top
  unfold P budget
  simp_rw [fun j => pass_cost H s (he j) (hu' j)]
  conv_rhs => rw [avg_add, avg_mul, avg_sub, avg_neg, avg_mul, avg_add, avg_const]
  have hg := mul_le_mul_of_nonneg_left
    (add_le_add (hx.drift F hz ht hu) (hY.drift G hy ht hu)) (sub_nonneg.mpr (s.strict hw).le)
  linarith

lemma gain {α β : ℝ} (h : β < α) (hb : 0 ≤ β) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < (1-t)*α + Real.log t * β := by
  have ha : 0 < α := lt_of_le_of_lt hb h
  let t := ((α+β)/2)/α
  have ht : 0 < t := div_pos (by linarith) ha
  have hu : t < 1 := (div_lt_one ha).mpr (by linarith)
  have hx : t * α = (α+β)/2 := div_mul_cancel₀ _ ha.ne'
  refine ⟨t,ht,hu,?_⟩
  have x : 0 < (1-t) * (t*α - β) := mul_pos (by linarith) (by linarith)
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at e
  have u := mul_le_mul_of_nonneg_right e ht.le
  rw [sub_mul,inv_mul_cancel₀ ht.ne',one_mul] at u
  apply pos_of_mul_pos_left _ ht.le
  linarith [mul_le_mul_of_nonneg_right u hb]

end GroupCompression
