import PeakPressure.Maps
import PeakPressure.Price

/-! Selecting the first crossing of either clock gives uniform length and overshoot. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable (L : Family ι) (K : Set (ℝ × ℝ)) (s : ℝ)

def continues : Prop := ∀ p ∈ K, ∃ i : ι, ∃ q ∈ K, p = L.letter i q

def terminal (n U : ℝ) (w : List ι) : Prop :=
  n ≤ clock L.A L.B s w ∧ clock L.A L.B s w ≤ n + U

variable {L K s} {l U n : ℝ}

theorem stop_aux (cur : L.continues K) (hl : ∀ i, l ≤ L.B i)
    (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U)
    (k : ℕ) (w : List ι) (p : ℝ × ℝ) (hp : p ∈ K)
    (hc : clock L.A L.B s w ≤ n+U) (hn : n ≤ clock L.A L.B s w + (k:ℝ)*l) :
    ∃ w' : List ι, w'.length ≤ w.length + k ∧ L.terminal s n U w' ∧
      ∃ q ∈ K, L.draw w p = L.draw w' q := by
  induction k generalizing w p with
  | zero =>
    exact ⟨w, by simp, ⟨by simpa using hn, hc⟩, p, hp, rfl⟩
  | succ k ih =>
    by_cases h : n ≤ clock L.A L.B s w
    · exact ⟨w, by omega, ⟨h,hc⟩, p, hp, rfl⟩
    obtain ⟨i,q,hq,e⟩ := cur p hp
    have bounds := step L.A L.B s hl ha hb w i
    obtain ⟨v,hv,eh,y,hy,f⟩ := ih (w ++ [i]) q hq
      (by linarith [bounds.2])
      (by rw [Nat.cast_succ, add_mul, one_mul] at hn; linarith [bounds.1])
    refine ⟨v, ?_, eh, y, hy, ?_⟩
    · simp only [List.length_append,List.length_singleton] at hv
      omega
    · rw [← f, draw_app, e]
      rfl

theorem stop (cur : L.continues K) (hl : ∀ i, l ≤ L.B i)
    (ha : ∀ i, L.A i ≤ U) (hb : ∀ i, L.B i ≤ U) (hu : 0 ≤ U)
    (k : ℕ) (hn0 : 0 ≤ n) (hn : n ≤ (k:ℝ)*l)
    (s : ℝ) (p : ℝ × ℝ) (hp : p ∈ K) :
    ∃ w : List ι, w.length ≤ k ∧ L.terminal s n U w ∧
      ∃ q ∈ K, p = L.draw w q := by
  have e : clock L.A L.B s [] = 0 := by simp [clock, peak, total]
  simpa [draw] using stop_aux (s:=s) (n:=n) cur hl ha hb k [] p hp
    (by rw [e]; exact add_nonneg hn0 hu) (by simpa [e] using hn)

end Family

end PeakPressure
