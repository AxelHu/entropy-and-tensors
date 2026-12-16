import PrefixColours.Annulus

/-! A uniform supersaturation version. The ambient palette and even the array may change with N. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

noncomputable section

lemma harmonic_mono : Monotone harmonic := by
  intro m n h
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro i hi
  exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le (by omega)⟩

lemma harmonic_grow (k m : ℕ) (hm : 0 < m) :
    harmonic m + (k:ℝ)/3 ≤ harmonic (2^k*m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    have hp : 1 ≤ 2^k * m := Nat.succ_le_of_lt (by positivity)
    linarith [harmonic_double hp]

lemma toll_lower {k N : ℕ} (hN : 2^k ≤ N) :
    (k:ℝ)/3 ≤ toll (N/2^k) N := by
  let m := N/2^k
  have hm : 1 ≤ m := Nat.div_pos hN (by positivity)
  have hn : 2^k*m ≤ N := Nat.mul_div_le _ _
  have hi := harmonic_grow k m hm
  have hh := harmonic_mono hn
  have hsub : harmonic m + toll m N = harmonic N := by
    unfold harmonic pts toll
    exact sum_Ico_consecutive _ (by omega) (Nat.succ_le_succ (Nat.div_le_self N _))
  change _ ≤ toll m N
  linarith

variable {α : Type*} [DecidableEq α] {C : ℕ × ℕ → α}

theorem density {N k : ℕ} {r : ℝ} {S : Finset (ℕ × ℕ)}
    (hr : 0 ≤ r) (hl : r < Real.sqrt 2) (hk : r + 3 < (Real.sqrt 2 - r) * ((k:ℝ)/3))
    (hN : 2^k ≤ N) (hp : properOn S C)
    (hc : ∀ n, N/2^k < n → n ≤ N → ((marked S C n).card:ℝ) ≤ r*n) :
    N^2 < (2^k)^2 * (square N \ S).card := by
  let m := N/2^k
  let E := shell m N
  let R := (square N \ S).card
  have hk' : k ≠ 0 := by
    rintro rfl
    simp at hk
    linarith
  have hh : 1 < 2^k := one_lt_pow₀ (by omega) hk'
  have hn : m < N := Nat.div_lt_self (by omega) hh
  have hp' : properOn (E ∩ S) C := fun e he f hf =>
    hp e (mem_inter.mp he).2 f (mem_inter.mp hf).2
  have hc' : ∀ n ∈ Ico (m+1) (N+1), ((marked (E ∩ S) C n).card:ℝ) ≤ r*n := by
    intro n hi
    obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hi
    refine le_trans ?_ (hc n hn₁ (Nat.lt_succ_iff.mp hn₂))
    exact_mod_cast card_le_card (image_subset_image (f := C) (inter_subset_inter
      (Subset.refl (square n)) (inter_subset_right (s₁ := E) (s₂ := S))))
  have ha := annular_bound hn hr (inter_subset_left (s₁ := E) (s₂ := S)) hp' hc'
  have ht : r + 3 < (Real.sqrt 2 - r) * toll m N :=
    hk.trans_le (mul_le_mul_of_nonneg_left (toll_lower hN) (sub_nonneg.mpr hl.le))
  have hb : (E \ (E ∩ S)).card ≤ R := by
    apply card_le_card
    intro e he
    obtain ⟨hu,hv⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,fun hes => hv (mem_inter.mpr ⟨hu,hes⟩)⟩
  have hc₂ : 2 / ((m:ℝ)+1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc₃ : 1 < (R:ℝ) * g (m+1) := by
    have hi := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hb : ((E \ (E ∩ S)).card:ℝ) ≤ R) (g_pos (Nat.succ_pos m)).le
    unfold E at *
    linarith
  have hR : (m+1)^2 < R := by
    rw [g,Nat.cast_add,Nat.cast_one] at hc₃
    field_simp at hc₃
    have hq : ((m:ℝ)+1)^2 < R := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast hq
  have hN' : N < 2^k * (m+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2^k)).mp (Nat.lt_succ_self m)
  have hi := Nat.pow_le_pow_left hN'.le 2
  rw [mul_pow] at hi
  exact hi.trans_lt (Nat.mul_lt_mul_of_pos_left hR (by positivity))
end

end PrefixColours
