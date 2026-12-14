import GroupCompression.Filtration

/-! Uniform quotient widths control an exponential potential. -/
noncomputable section
namespace GroupCompression
open Finset
variable {L : Type*} [Lattice L] {z a : L} {I : Type*} [Finite I]

def Wide (s : Scale L) (z a : L) (X : I → L) (r : ℝ) : Prop :=
  (∀ i, z ≤ X i ∧ X i ≤ a) ∧ ∀ y, z ≤ y → y ≤ a →
    r * (s.w a - s.w y) ≤ avg (fun i => s.w (X i) - s.w (y ⊓ X i))

lemma avg_neg (f : I → ℝ) : avg (fun i => -f i) = -avg f := by
  simpa only [neg_one_mul] using avg_mul (-1) f

lemma avg_sub (f g : I → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  simp only [sub_eq_add_neg,avg_add,avg_neg]

lemma avg_sum {J : Type*} (S : Finset J) (f : I → J → ℝ) :
    avg (fun i => ∑ j ∈ S, f i j) = ∑ j ∈ S, avg (fun i => f i j) := by
  letI := Fintype.ofFinite I
  simp only [avg_def]
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

variable [Nonempty I]

lemma avg_exists (f : I → ℝ) : ∃ i, avg f ≤ f i := by
  letI := Fintype.ofFinite I
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  refine ⟨i,?_⟩
  have h := avg_le (f := f) (g := fun _ => f i) (fun j => hi _ (mem_univ j))
  rwa [avg_const] at h

variable (F : Flag z a) {s : Scale L} {X : I → L} {t r : ℝ}
omit [Nonempty I] in
lemma Wide.expected (h : Wide s z a X r) (ht : 0 < t) (hu : t < 1) :
    r * F.charge s a t ≤ avg (fun i => F.charge s (X i) t) := by
  have u (j : ℕ) : s.w (F.f (j+1) ⊓ a) = s.w (F.f (j+1)) := by
    rw [inf_eq_left.mpr (F.hi _)]
  have base := h.2 z le_rfl F.bounds
  simp_rw [fun i => inf_eq_left.mpr (h.1 i).1] at base
  unfold Flag.charge
  rw [avg_add, avg_mul,avg_mul,avg_sum, mul_add,mul_left_comm r, mul_left_comm r (1-t),
      Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_left base (pow_pos ht _).le)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu.le)
  apply sum_le_sum
  intro j _
  rw [u,avg_mul,mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (h.2 _ (F.lo _) (F.hi _)) (pow_pos ht _).le

lemma Wide.charge_next (h : Wide s z a X r) (ht : 0 < t) (hu : t < 1) :
    avg (fun i => (F.add (X i)).charge s a t) ≤
      (1 - (1-t)*r) * F.charge s a t := by
  have e (i : I) : (F.add (X i)).charge s a t =
      F.charge s a t - (1-t) * F.charge s (X i) t := by
    rw [Flag.charge_eq, Flag.charge_eq,
      F.increment s t _ (h.1 i).1 (h.1 i).2]
    ring
  simp_rw [e]
  rw [avg_sub,avg_const,avg_mul]
  linarith [mul_le_mul_of_nonneg_left (h.expected F ht hu) (sub_nonneg.mpr hu.le)]

lemma Flag.charge_pos (s : Scale L) (h : z < a) (ht : 0 < t) (hu : t < 1) :
    0 < F.charge s a t := by
  unfold charge
  refine add_pos_of_pos_of_nonneg (mul_pos (pow_pos ht _) (sub_pos.mpr (s.strict h))) ?_
  refine mul_nonneg (sub_nonneg.mpr hu.le) (sum_nonneg ?_)
  intro j _
  exact mul_nonneg (pow_pos ht _).le (sub_nonneg.mpr (s.strict.monotone inf_le_right))

lemma Wide.drift (h : Wide s z a X r) (hz : z < a) (ht : 0 < t) (hu : t < 1) :
    avg (fun i => Real.log ((F.add (X i)).charge s a t)) ≤
      Real.log (F.charge s a t) - (1-t)*r := by
  have hp := F.charge_pos s hz ht hu
  have ee (i : I) : Real.log ((F.add (X i)).charge s a t) ≤
      Real.log (F.charge s a t) + ((F.charge s a t)⁻¹ * ((F.add (X i)).charge s a t) - 1) := by
    have hq := (F.add (X i)).charge_pos s hz ht hu
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne',div_eq_inv_mul] at hlog
    linarith
  have hh := avg_le ee
  rw [avg_add,avg_const,avg_sub,avg_const,avg_mul] at hh
  have u := mul_le_mul_of_nonneg_left (h.charge_next F ht hu) (inv_pos.mpr hp).le
  rw [mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one] at u
  linarith

end GroupCompression
