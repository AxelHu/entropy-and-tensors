import GroupCompression.Drift

/-! Recover a whole initial layer from the exponential potential. -/
noncomputable section
namespace GroupCompression
open Finset
variable {L : Type*} [Lattice L] {z a : L}

lemma Scale.gap [Finite L] (s : Scale L) (h : z < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ b, b < a → d ≤ s.w a - s.w b := by
  classical
  letI := Fintype.ofFinite L
  let S := univ.filter (fun b => b < a)
  obtain ⟨b,hb,he⟩ := exists_min_image S (fun b => s.w a - s.w b)
    ⟨z,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨_,sub_pos.mpr (s.strict (mem_filter.mp hb).2),
    fun c hc => he c (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩

namespace Flag
variable (F : Flag z a) (s : Scale L) {t d : ℝ}

lemma first_drop (h : z < a) : ∃ k, k ≤ F.h ∧ F.f k = a ∧ F.f (k+1) < a := by
  classical
  have e : ∃ j, F.f (j+1) < a := ⟨F.h,by rw [F.tail _ (by omega)]; exact h⟩
  refine ⟨Nat.find e,Nat.find_min' e (by rw [F.tail _ (by omega)]; exact h),?_,Nat.find_spec e⟩
  generalize he : Nat.find e = k
  cases k with
  | zero => exact F.start
  | succ m =>
    have q := Nat.find_min e (show m < Nat.find e by omega)
    exact (F.hi _).eq_or_lt.resolve_right q

lemma start_lower (h : z < a) (ht : 0 < t) (hu : t < 1)
    (hd : 0 < d) (hs : ∀ b, b < a → d ≤ s.w a - s.w b) :
    ∃ k, F.f k = a ∧ (1-t)*d*t^k ≤ F.charge s a t := by
  obtain ⟨k,hk,he,hl⟩ := F.first_drop h
  refine ⟨k,he,?_⟩
  have w := sub_pos.mpr hu
  have g (j : ℕ) (_ : j ∈ range F.h) :
      0 ≤ t ^ j * (s.w a - s.w (F.f (j+1) ⊓ a)) :=
    mul_nonneg (pow_pos ht _).le (sub_nonneg.mpr (s.strict.monotone inf_le_right))
  unfold charge
  rcases hk.eq_or_lt with rfl|hh
  · apply le_add_of_le_of_nonneg _ (mul_nonneg w.le (sum_nonneg g))
    rw [mul_comm _ (t^_)]
    apply mul_le_mul_of_nonneg_left _ (pow_pos ht _).le
    exact (mul_le_of_le_one_left hd.le (by linarith)).trans (hs _ h)
  · apply le_add_of_nonneg_of_le (mul_nonneg (pow_pos ht _).le (sub_nonneg.mpr (s.strict h).le))
    rw [mul_assoc,mul_comm d]
    apply mul_le_mul_of_nonneg_left _ w.le
    refine le_trans ?_ (single_le_sum g (mem_range.mpr hh))
    rw [inf_eq_left.mpr (F.hi _)]
    exact mul_le_mul_of_nonneg_left (hs _ hl) (pow_pos ht _).le

lemma advance (h : z < a) (ht : 0 < t) (hu : t < 1)
    (hd : 0 < d) (hs : ∀ b, b < a → d ≤ s.w a - s.w b) :
    ∃ k, F.f k = a ∧
      -Real.log (F.charge s a t) ≤ -(k:ℝ)*Real.log t - Real.log ((1-t)*d) := by
  obtain ⟨k,hk,he⟩ := F.start_lower s h ht hu hd hs
  have u := mul_pos (sub_pos.mpr hu) hd
  have p := Real.log_le_log (mul_pos u (pow_pos ht _)) he
  rw [Real.log_mul u.ne' (pow_pos ht _).ne',Real.log_pow] at p
  exact ⟨k,hk,by linarith⟩

lemma pay_min {k : ℕ} (h : F.f k = a) (hz : z < a) :
    (k:ℝ) * (s.w a - s.w z) ≤ F.area s 1 := by
  have hh : k ≤ F.h := by
    by_contra! hb
    rw [F.tail _ hb] at h
    exact hz.ne h
  have hv : ∑ j ∈ range k, (1:ℝ)^j * (s.w (F.f (j+1)) - s.w z) =
      (k:ℝ) * (s.w a - s.w z) := by
    have e (j : ℕ) (hj : j ∈ range k) : F.f (j+1) = a :=
      le_antisymm (F.hi _) (h.symm.le.trans (F.anti (Nat.succ_le_of_lt (mem_range.mp hj))))
    rw [sum_congr rfl (fun j hj => by rw [e j hj,one_pow,one_mul])]
    simp [mul_sub]
  rw [← hv]
  apply sum_le_sum_of_subset_of_nonneg (range_mono hh)
  intro j _ _
  exact mul_nonneg (pow_pos one_pos _).le (sub_nonneg.mpr (s.strict.monotone (F.lo _)))

end Flag
end GroupCompression
