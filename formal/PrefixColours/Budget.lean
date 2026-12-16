import PrefixColours.Fibres

/-! A lower bound valid at every prefix length. Accumulated deficits cannot outgrow excesses. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

noncomputable section

variable {α : Type*} [DecidableEq α]

lemma charge_total (S : Finset (ℕ × ℕ)) (C : ℕ × ℕ → α) (N : ℕ) :
    ∑ c ∈ marked S C N, charge S C N c =
    (marked S C N).card * (1 / ((N:ℝ)+1)) + ∑ n ∈ pts N, (marked S C n).card * g n := by
  unfold charge
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hh : (marked S C N).filter (fun c => c ∈ marked S C n) = marked S C n := by
    ext x
    rw [mem_filter]
    exact and_iff_right_of_imp (fun hh => marked_mono S C (Nat.lt_succ_iff.mp (mem_Ico.mp hn).2) hh)
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul]

theorem partial_budget {S : Finset (ℕ × ℕ)} {C : ℕ × ℕ → α} (hs : properOn S C) (N : ℕ) :
    (∑ e ∈ square N ∩ S, value e) / 4 ≤
    (marked S C N).card * (1 / ((N:ℝ)+1)) + ∑ n ∈ pts N, (marked S C n).card * g n := by
  have h₁ := sum_le_sum (s := marked S C N) fun _ hc => fibre_charge hs hc
  have h₂ : ∀ e ∈ square N ∩ S, C e ∈ marked S C N := fun _ he => mem_image_of_mem C he
  unfold fibre at h₁
  rw [sum_fiberwise_of_maps_to h₂,←mul_sum,charge_total] at h₁
  linarith

lemma marked_all {n N : ℕ} (C : ℕ × ℕ → α) (h : n ≤ N) :
    marked (square N) C n = symbols C n := by
  rw [marked,inter_eq_left.mpr (square_mono h),symbols]

theorem prefix_budget {C : ℕ × ℕ → α} (hs : separate C) (N : ℕ) :
    Real.sqrt 2 * harmonic N - 2 ≤
    (symbols C N).card * (1 / ((N:ℝ)+1)) + ∑ n ∈ pts N, (symbols C n).card * g n := by
  have hh : properOn (square N) C := by
    intro e he e' he'
    obtain ⟨hi,hj,hn⟩ := square_mem.mp he
    obtain ⟨hi',hj',hn'⟩ := square_mem.mp he'
    exact hs e e' (mem_Ico.mp hi).1 (mem_Ico.mp hj).1 hn
      (mem_Ico.mp hi').1 (mem_Ico.mp hj').1 hn'
  have hm : ∑ n ∈ pts N, (marked (square N) C n).card * g n =
      ∑ n ∈ pts N, (symbols C n).card * g n :=
    sum_congr rfl fun _ hn => by rw [marked_all C (Nat.lt_succ_iff.mp (mem_Ico.mp hn).2)]
  have h := partial_budget hh N
  rw [inter_self,marked_all C le_rfl,hm] at h
  linarith [value_total N]

lemma harmonic_double {N : ℕ} (hN : 1 ≤ N) : harmonic N + 1/3 ≤ harmonic (2*N) := by
  unfold harmonic pts
  rw [← sum_Ico_consecutive _ (show 1 ≤ N+1 by omega) (show N+1 ≤ 2*N+1 by omega)]
  apply add_le_add_right
  calc
    (1:ℝ)/3 = ∑ _ ∈ Ico (N+1) (2*N+1), (1:ℝ)/(3*N) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico, show 2*N+1-(N+1)=N by omega]
      have hp : 0 < N := hN
      field_simp
    _ ≤ _ := by
      refine sum_le_sum fun j hj => one_div_le_one_div_of_le (by positivity) ?_
      have ht := (mem_Ico.mp hj).2
      exact_mod_cast (show j+1 ≤ 3*N by omega)

lemma harmonic_big (R : ℝ) : ∃ N : ℕ, R < harmonic N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3*R)
  suffices ∀ m : ℕ, ∃ N : ℕ, 1 ≤ N ∧ (m:ℝ)/3 ≤ harmonic N by
    obtain ⟨N,_,hn⟩ := this k
    exact ⟨N,by linarith⟩
  intro m
  induction m with
  | zero =>
    exact ⟨1,le_rfl,by unfold harmonic; rw [Nat.cast_zero,zero_div]; positivity⟩
  | succ m ih =>
    obtain ⟨N,hN,hh⟩ := ih
    exact ⟨2*N,by omega,by rw [Nat.cast_succ]; linarith [harmonic_double hN]⟩

lemma cost_ceiling {f : ℕ → ℕ} {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : ∀ n, (f n : ℝ) ≤ r*n + c) (N : ℕ) :
    (f N:ℝ) * (1 / ((N:ℝ)+1)) + ∑ n ∈ pts N, (f n:ℝ) * g n ≤
      r * harmonic N + r + 2*c := by
  have hu : (f N:ℝ) * (1 / ((N:ℝ)+1)) ≤ r + c := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    nlinarith [h N, (show (0:ℝ) ≤ N by positivity)]
  have hv : ∑ n ∈ pts N, (f n:ℝ) * g n ≤
      ∑ n ∈ pts N, (r * (1/((n:ℝ)+1)) + c * g n) := by
    apply sum_le_sum
    intro n hn
    have hn' : 0 < n := (mem_Ico.mp hn).1
    have hh : (n:ℝ) * g n = 1/((n:ℝ)+1) := by unfold g; field_simp
    rw [←hh]
    linarith [mul_le_mul_of_nonneg_right (h n) (g_pos hn').le]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hv
  unfold harmonic
  linarith [mul_le_mul_of_nonneg_left (pts_g N) hc]

theorem arbitrarily_large {C : ℕ × ℕ → α} (hs : separate C)
    (r : ℝ) (hr : r < Real.sqrt 2) (N : ℕ) :
    ∃ n ≥ N, r*n < ((symbols C n).card:ℝ) := by
  by_contra! bad
  have hr' : 0 ≤ r := by
    have hn : 0 ≤ r * ((N+1:ℕ):ℝ) :=
      (Nat.cast_nonneg _).trans (bad _ (show N ≤ N+1 by omega))
    exact nonneg_of_mul_nonneg_left hn (by positivity)
  let c := ((symbols C N).card:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hh : ∀ n, ((symbols C n).card:ℝ) ≤ r*n + c := by
    intro n
    rcases le_total N n with h|h
    · exact (bad n h).trans (le_add_of_nonneg_right hc)
    · have hle : ((symbols C n).card:ℝ) ≤ c := by
        unfold c
        exact_mod_cast card_le_card (symbols_mono C h)
      exact hle.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨M,hM⟩ := harmonic_big ((r+2*c+2)/(Real.sqrt 2 - r))
  rw [div_lt_iff₀ (by linarith : 0 < Real.sqrt 2 - r)] at hM
  linarith [prefix_budget hs M,cost_ceiling (f := fun n => (symbols C n).card) hr' hc hh M]
end

end PrefixColours
