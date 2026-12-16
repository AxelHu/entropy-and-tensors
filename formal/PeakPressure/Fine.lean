import PeakPressure.Double

/-! At most one logarithm in the pressure estimate and none if even one of the two tests is strict. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family

variable {L : Family ι} {K : Set (ℝ × ℝ)} {l U s d n C J R : ℝ} {k : ℕ}

theorem insert_day (hlA : ∀ i, l ≤ L.A i) (hlB : ∀ i, l ≤ L.B i)
    (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (s : ℝ)
    (v z : List ι) (i : ι) :
    clock L.A L.B s (v++z)+l ≤ clock L.A L.B s ((v++[i])++z) := by
  unfold clock
  split
  · rw [peak_app,peak_app,max_add]
    apply max_le_max
    · linarith [(step_bounds L.A L.B hlB ha hb v i).1]
    rw [total_app,total,total]
    linarith [hlA i]
  rw [total_app,total_app,total_app,total,total]
  linarith [hlB i]

variable [Fintype ι]

theorem one_log (cur : L.continues K) (hlA : ∀ i, l ≤ L.A i) (hlB : ∀ i, l ≤ L.B i)
    (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (hl : 0 < l) (hu : 0 ≤ U)
    (hn0 : 0 ≤ n) (hn : n ≤ (k:ℝ)*l)
    (cover : profile K d C) (r : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R) (c : 0 ≤ C) (hs : 0 ≤ s)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.A i) * J) (hd : d ≤ 1)
    (hf : ∑ i, dy (-front L.A L.B s i) ≤ 1)
    (hg : ∑ i, dy (-back L.A L.B s d i) ≤ 1)
    {P : Finset (ℝ × ℝ)} (hp : separated P n) (hK : ∀ p ∈ P, p ∈ K) :
    (P.card:ℝ) ≤ C * (R+J+1) * dy (s*(n+U)) *
      (min (tailBill (front L.A L.B s) k) (tailBill (back L.A L.B s d) k) * ((U+l)/l)) := by
  classical
  let T : List ι → Finset (ℝ × ℝ) := fun w => P.filter fun p =>
    L.terminal s n U w ∧ L.span K w p
  let b := C * (R+J+1) * dy (s*(n+U))
  have hb' : 0 ≤ b := mul_nonneg (by positivity) (dy_pos _).le
  have cover' : ∀ p ∈ P, ∃ w ∈ words ι k, p ∈ T w := by
    intro p hm
    obtain ⟨w,hw,he,hq⟩ := stop cur hlB ha hb hu k hn0 hn s p (hK p hm)
    exact ⟨w,mem_words.mpr hw,mem_filter.mpr ⟨hm,he,hq⟩⟩
  have cost : ∀ w ∈ words ι k, ((T w).card:ℝ) ≤
      b * (cuts (L.charge s d) w * token n U (clock L.A L.B s w)) := by
    intro w _
    by_cases had : (T w).Nonempty
    · obtain ⟨p,hm⟩ := had
      have hw := (mem_filter.mp hm).2.1
      rw [token,if_pos (show n ≤ clock L.A L.B s w ∧ clock L.A L.B s w ≤ n + U from hw),mul_one]
      refine soft_budget cover r hR hw hj hJ hs hd c ?_ ?_
      · intro p g q f
        exact hp p (mem_filter.mp g).1 q (mem_filter.mp f).1
      · intro p g
        exact (mem_filter.mp g).2.2
    · rw [not_nonempty_iff_eq_empty.mp had, card_empty, Nat.cast_zero]
      exact mul_nonneg hb' (mul_nonneg (cuts_nn (fun _ _ => (dy_pos _).le) _) (token_nn _ _ _))
  refine (count_cover _ cover' cost).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (every_cut hf hg hl hu n k (clock L.A L.B s)
    (fun w i => (step L.A L.B s hlB ha hb w i).1) (insert_day hlA hlB ha hb s)) hb'

end Family

end PeakPressure
