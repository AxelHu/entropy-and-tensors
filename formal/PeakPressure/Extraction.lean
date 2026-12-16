import PeakPressure.Roots
import PeakPressure.Cubic

/-! Extract one profitable synchronous family by the pigeonhole principle, without Stirling estimates. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Filter
variable [Fintype ι] [DecidableEq ι]

theorem gain (P : ι → ℝ) (n : ℕ) :
    (∑ i, dy (-P i))^n ≤ ∑ w ∈ words ι n, dy (-total P w) := by
  induction n with
  | zero => simp [words,total]
  | succ n ih =>
    rw [sum_words,pow_succ']
    simp only [total,neg_zero,neg_add,dy_add,dy_zero,← mul_sum,← sum_mul]
    exact (mul_le_mul_of_nonneg_left ih (sum_nonneg fun _ _ => (dy_pos _).le)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem profitable {r : ℝ} (hr : 1 < r) (k : ℕ) :
    ∃ n : ℕ, ((n:ℝ)+1)^k < r^n := by
  have h := ((isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) k hr).const_mul_left
    ((2:ℝ)^k)).def (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨n,he,h1⟩ := (h.and (eventually_ge_atTop 1)).exists
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hp : 0 < r^n := pow_pos (zero_lt_one.trans hr) _
  simp only [Real.norm_eq_abs, abs_of_pos hp,← mul_pow] at he
  have hle := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity)
    (show (n:ℝ)+1 ≤ 2*n by linarith) k
  exact ⟨n, hle.trans_lt (by linarith [le_abs_self ((2*(n:ℝ))^k)])⟩

def label (n : ℕ) (w : List ι) (i : ι) : Fin (n+1) :=
  ⟨min (w.count i) n, Nat.lt_succ_iff.mpr (min_le_right _ _)⟩

theorem sync {n : ℕ} {w v : List ι} (h : w ∈ words ι n) (g : v ∈ words ι n)
    (he : label n w = label n v) : w.Perm v := by
  rw [List.perm_iff_count]
  intro i
  have hw : w.count i ≤ n := List.count_le_length.trans (mem_words.mp h)
  have hv : v.count i ≤ n := List.count_le_length.trans (mem_words.mp g)
  have hh := congrArg Fin.val (congrFun he i)
  simpa [label,min_eq_left hw,min_eq_left hv] using hh

omit [Fintype ι] [DecidableEq ι] in
theorem total_map (a : ι → ℝ) (w : List ι) : total a w = (w.map a).sum := by
  induction w <;> simp_all [total]

omit [Fintype ι] [DecidableEq ι] in
theorem total_perm (a : ι → ℝ) {w v : List ι} (h : w.Perm v) : total a w = total a v := by
  rw [total_map,total_map]
  exact (h.map a).sum_eq

theorem extract {P : ι → ℝ} (hp : 1 < ∑ i, dy (-P i)) :
    ∃ (v : List ι) (W : Finset (List ι)), v ≠ [] ∧
      (∀ w ∈ W, w.Perm v) ∧ dy (total P v) < (W.card:ℝ) := by
  obtain ⟨n,hn⟩ := profitable hp (Fintype.card ι)
  let F := fun u : ι → Fin (n+1) => (words ι n).filter fun w => label n w = u
  let f := fun w => dy (-total P w)
  have h : ∃ u, 1 < ∑ w ∈ F u, f w := by
    by_contra! he
    have hk := sum_le_sum (s:=univ) (fun u _ => he u)
    unfold F at hk
    rw [sum_fiberwise, sum_const, nsmul_eq_mul, mul_one,card_univ,Fintype.card_fun,
      Fintype.card_fin] at hk
    push_cast at hk
    exact (not_lt_of_ge hk) (hn.trans_le (gain P n))
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ : (F u).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h', sum_empty] at hu
    exact (not_lt_of_ge zero_le_one) hu
  have hg : ∀ w ∈ F u, w.Perm v := by
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨hv,hf⟩ := mem_filter.mp hv
    exact sync hw hv (he.trans hf.symm)
  have hval : dy (total P v) < ((F u).card:ℝ) := by
    have h0 := sum_congr (s₁:=F u) (s₂:=F u) rfl (f:=f) (g:=fun _ => dy (-total P v))
      (fun w hw => by unfold f;rw [total_perm P (hg w hw)])
    rw [h0,sum_const,nsmul_eq_mul] at hu
    have hh := mul_lt_mul_of_pos_right hu (dy_pos (total P v))
    rwa [one_mul,mul_assoc,dy_scale,neg_add_cancel,dy_zero,mul_one] at hh
  refine ⟨v,F u,?_,hg,hval⟩
  intro hz
  have h1 : F u ⊆ {[]} := by
    intro w hw
    have hw' := (hg w hw).length_eq
    rw [hz] at hw'
    simpa using hw'
  have h2 := card_le_card h1
  rw [card_singleton] at h2
  rw [hz,total,dy_zero] at hval
  exact (not_lt_of_ge (show ((F u).card:ℝ) ≤ 1 by exact_mod_cast h2)) hval

end PeakPressure
