import WeakEmbeddings.Few
import WeakEmbeddings.Jump

/-! At most five copies of the average boundary loss are needed, regardless of horizon. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}


lemma trunc_sum {U V : ℕ} (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (h : U ≤ V) :
    ∑ j ∈ range U, f j ≤ ∑ j ∈ range V, f j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => hf i

lemma offset_sum {U V : ℕ} (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (h : U+n ≤ V) :
    ∑ j ∈ range U, f (j+n) ≤ ∑ j ∈ range V, f j := by
  apply le_trans _ (trunc_sum f hf (by omega : n+U ≤ V))
  rw [sum_range_add]
  exact le_add_of_nonneg_of_le (sum_nonneg fun i _ => hf i)
    (sum_le_sum fun i _ => by rw [add_comm])

lemma early_sum (U l : ℕ) : (∑ i ∈ range U, pulse (i < l)) ≤ l := by
  apply le_trans (trunc_sum (fun i => pulse (i < l)) (fun _ => pulse_nonneg _)
    (Nat.le_max_left U l))
  have he : (range (max U l)).filter (fun i => i < l) = range l := by
    ext; simp;omega
  rw [show (∑ i ∈ range (max U l), pulse (i < l)) =
      (#((range (max U l)).filter (fun i => i < l)):ℝ) from ?_,he,card_range]
  calc
    _ = ∑ i ∈ range (max U l), if i < l then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i < l <;> simp [pulse,hi]
    _ = _ := sum_boole _ _

namespace Book
variable (e : m.Book θ T B) (a : Page B T) {U J : ℕ}

def Win (l H W n i J : ℕ) :=
  e.Live a l H W n i ∧ e.state a l i ∉ m.bad l n J

lemma same_win {b : Page B T} (h : e.Same a b i H) (ha : e.Win a l H W n i J) :
    e.Win b l H W n i J :=
  ⟨e.same_live a h ha.1,by
    rw [e.same_state a h ha.1.1.2.2.1 (by have := ha.1.1.2.1;omega)]
    exact ha.2⟩

lemma win_point (ht : i+W ≤ T) (l H n J : ℕ) :
    1 ≤ pulse (e.Win a l H W n i J) + pulse (i < l) + pulse (¬e.gap a i H l) +
      pulse (¬e.ready a i H W) + pulse (e.Few a l H W n i) +
      pulse (e.visit a (m.bad l n J) l H W i) := by
  unfold pulse
  split_ifs <;> norm_num
  unfold Win Live Few visit OpenAt at *
  grind

lemma win_day (ht : i+W ≤ T) (hw : n ≤ W) (hh : n+l ≤ H) (J : ℕ) :
    1 ≤ av univ (fun a => pulse (e.Win a l H W n i J)) + pulse (i < l) +
      av univ (fun a => pulse (¬e.gap a i H l)) +
      av univ (fun a => pulse (¬e.ready a i H W)) +
      4 * av univ (fun a => pulse (¬e.gap a (i+n) H l)) +
      av univ (fun a => pulse (e.visit a (m.bad l n J) l H W i)) := by
  have hx := le_av (pages e) (fun a _ => e.win_point a ht l H n J)
  simp only [av_add,av_const (pages e)] at hx
  exact hx.trans (add_le_add (add_le_add le_rfl (e.few_day i hw hh)) le_rfl)

lemma win_total (ht : U+W ≤ T) (hw : n ≤ W) (hh : n+l ≤ H) (J : ℕ) :
    (U:ℝ) ≤ total (fun a i => pulse (e.Win a l H W n i J)) U + l +
      5*e.misses H l + e.lacks H W + visits (m.bad l n J) e l H W := by
  have hs := sum_le_sum (s:=range U) (fun i hi => e.win_day
    (show i+W ≤ T by have := mem_range.mp hi;omega) hw hh J)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum] at hs
  have h₁ := trunc_sum (fun i => av univ (fun a => pulse (¬e.gap a i H l)))
    (fun _ => av_nonneg (fun _ _ => pulse_nonneg _)) (by omega : U ≤ T)
  have h₂ := offset_sum (fun i => av univ (fun a => pulse (¬e.gap a i H l)))
    (fun _ => av_nonneg (fun _ _ => pulse_nonneg _)) (by omega : U+n ≤ T)
  have h₃ := trunc_sum (fun i => av univ (fun a => pulse (¬e.ready a i H W)))
    (fun _ => av_nonneg (fun _ _ => pulse_nonneg _)) (by omega : U ≤ T-W)
  have h₄ := trunc_sum (fun i => av univ (fun a => pulse (e.visit a (m.bad l n J) l H W i)))
    (fun _ => av_nonneg (fun _ _ => pulse_nonneg _)) (by omega : U ≤ T)
  rw [visits,av_sum]
  unfold misses lacks total
  unfold visit at hs h₄
  linarith only [hs,h₁,h₂,h₃,h₄,early_sum U l]

end Book
end World
end WeakEmbeddings
