import PeakPressure.Net

/-! Cover each point in a nearly optimally scaled horizontal cylinder, irrespective of the vertical multiplier. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

namespace Family
variable {L : Family ι} {K : Set (ℝ × ℝ)} {l U n e R r : ℝ}

theorem stop_x_aux (cur : L.continues K) (hl : ∀ i, l ≤ L.A i)
    (ha : ∀ i, L.A i ≤ U)
    (k : ℕ) (w : List ι) (p : ℝ × ℝ) (hp : p ∈ K)
    (hc : total L.A w ≤ n+U) (hn : n ≤ total L.A w + (k:ℝ)*l) :
    ∃ w' : List ι, n ≤ total L.A w' ∧ total L.A w' ≤ n + U ∧
      ∃ q ∈ K, L.draw w p = L.draw w' q := by
  induction k generalizing w p with
  | zero =>
    exact ⟨w, by simpa using hn, hc, p, hp, rfl⟩
  | succ k ih =>
    by_cases h : n ≤ total L.A w
    · exact ⟨w, h,hc, p, hp, rfl⟩
    obtain ⟨i,q,hq,e⟩ := cur p hp
    obtain ⟨v,hv,eh,y,hy,f⟩ := ih (w ++ [i]) q hq
      (by simp only [total_app,total,add_zero]; linarith [ha i])
      (by rw [Nat.cast_succ, add_mul, one_mul] at hn
          simp only [total_app,total,add_zero]; linarith [hl i])
    exact ⟨v, hv, eh, y, hy, by rw [← f, draw_app, e]; rfl⟩

theorem tunnel (cur : L.continues K) (hl : ∀ i, l ≤ L.A i) (hl0 : 0 < l)
    (ha : ∀ i, L.A i ≤ U) (hu : 0 ≤ U)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R)
    (hr : 0 ≤ r) (hsmall : R ≤ dy r / 4) (he : 0 ≤ e) (p : ℝ × ℝ) (hp : p ∈ K) :
    ∃ w : List ι, total L.A w ≤ e+r+U ∧ ∀ q ∈ K, |p.1-(L.draw w q).1| ≤ dy (-e)/4 := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((e+r)/l)
  obtain ⟨w,hlo,hhi,z,hz,hp'⟩ := stop_x_aux (n:=e+r) cur hl ha k [] p hp
    (by simp [total];linarith) (by simpa [total] using (div_le_iff₀ hl0).mp hk)
  refine ⟨w,hhi,?_⟩
  intro q hq
  change p = L.draw w z at hp'
  rw [hp',horiz]
  refine (mul_le_mul_of_nonneg_left ((hR z hz q hq).trans hsmall) (dy_pos _).le).trans ?_
  rw [← mul_div_assoc,dy_scale]
  exact div_le_div_of_nonneg_right (dy_mono (by linarith)) (by norm_num)

end Family

end PeakPressure
