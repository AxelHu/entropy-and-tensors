import PeakPressure.Open
import PeakPressure.Limit

/-! Simultaneous contraction of all long products in the chosen coordinates. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

theorem toll {A : ι → ℝ} {l : ℝ} (h : ∀ i, l ≤ A i) (w : List ι) :
    (w.length:ℝ)*l ≤ total A w := by
  induction w with
  | nil => simp [total]
  | cons i w ih =>
    rw [List.length_cons,Nat.cast_succ,total]
    linarith [h i]

theorem slack {A B : ι → ℝ} {l : ℝ} (ha : ∀ i, l ≤ A i)
    (hb : ∀ i, l ≤ B i) (w : List ι) :
    -total B w+(peak A B w-total A w) ≤ -(w.length:ℝ)*l := by
  obtain ⟨v,z,rfl,e⟩ := attain A B w
  rw [e,total_app,total_app,List.length_append,Nat.cast_add]
  linarith [toll ha z,toll hb v]

namespace Family
variable {L : Family ι} {l R J : ℝ} {p q : ℝ × ℝ}

theorem decay (ha : ∀ i, l ≤ L.A i) (hb : ∀ i, l ≤ L.B i)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (h : dist p q ≤ R) (w : List ι) :
    dist (L.draw w p) (L.draw w q) ≤
      (1+(w.length:ℝ)*J)*R*(dy (-l))^w.length := by
  have hr := dist_nonneg.trans h
  have hr' := dy_pos (-(w.length:ℝ)*l)
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.length) hj
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
  have he : dy (-l)^w.length = dy (-(w.length:ℝ)*l) := by
    rw [dy, dy, ← Real.rpow_mul_natCast (by norm_num)]
    congr 1;ring
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,he,max_le_iff,L.horiz]
  have hl (T : ι → ℝ) (ht' : ∀ i, l ≤ T i) :
      dy (-total T w) ≤ dy (-(w.length:ℝ)*l) :=
    dy_mono (by linarith [toll ht' w])
  have hx := mul_le_mul (hl _ ha) h.1 (abs_nonneg _) hr'.le
  have hy := mul_le_mul (hl _ hb) h.2 (abs_nonneg _) hr'.le
  have hz := mul_le_mul_of_nonneg_left
    (mul_le_mul (dy_mono (slack ha hb w)) h.1 (abs_nonneg _) hr'.le) ht
  rw [dy_add] at hz
  constructor
  · nlinarith only [hx,mul_nonneg ht (mul_nonneg hr hr'.le)]
  · refine (L.vertical hj hJ w p q).trans ?_
    linarith only [hy,hz]

theorem continuation {K : Set (ℝ × ℝ)} (cur : L.continues K) (p : ℝ × ℝ)
    (hp : p ∈ K) (k : ℕ) : ∃ w : List ι, w.length = k ∧ ∃ q ∈ K, p = L.draw w q := by
  induction k generalizing p with
  | zero => exact ⟨[],rfl,p,hp,rfl⟩
  | succ k ih =>
    obtain ⟨i,q,hq,e⟩ := cur p hp
    obtain ⟨w,hw,r,hr,er⟩ := ih q hq
    exact ⟨i::w,by simp [hw],r,hr,by rw [e,er,draw_cons]⟩

end Family

end PeakPressure
