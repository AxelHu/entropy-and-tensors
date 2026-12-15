import WeakEmbeddings.Wins

/-! A fixed yield from every sufficiently large experiment with the selected lag. -/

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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def yieldRate (m : World E F A) (d : ℕ) := m.gain / ((2:ℝ)^d*8)

lemma yield_pos (m : World E F A) (d : ℕ) : 0 < m.yieldRate d :=
  div_pos m.gain_pos (by positivity)

namespace Book
variable (e : m.Book θ T B) {δ : ℝ} {U K R J : ℕ}

lemma yield_day (h : m.Jump θ δ l n R J K)
    (hw : n+d ≤ W) (hd : m.Tests d) (hk : m.Accurate K) (hr : d ≤ R) (H i : ℕ) :
    m.gain*K*n * av univ (fun a => pulse (e.Win a l H W n i J)) ≤
      ((2:ℝ)^d*4) * av univ (fun a => e.wages a l H W n i δ K R J) := by
  rw [← av_mul,← av_mul]
  apply e.by_cells i H
  intro a
  rw [av_mul,av_mul,e.constant_cell a (f:=fun b => pulse (e.Win b l H W n i J))
    (fun b hb => congrArg pulse (propext
      ⟨e.same_win b (e.same_rev a hb),e.same_win a hb⟩))]
  rw [pulse]
  split
  · rename_i ha
    rw [mul_one]
    have ht := ha.1.1.2.1
    have hs := e.valid_desk a ha.1.1.2.2.1 ha.1.1.1 (show i+n ≤ T by omega)
    exact (h _ hs ha.1.2 ha.2).trans (e.ages a ha.1 δ hw hd hk hr J)
  rw [mul_zero]
  exact mul_nonneg (by positivity) (av_nonneg fun _ _ => e.wages_nn _ _ _ _ _ _ _ _ _ _)

lemma harvest (h : m.Jump θ δ l n R J K)
    (hw : n+d ≤ W) (hd : m.Tests d) (hk : m.Accurate K) (hr : d ≤ R)
    (ht : U+W ≤ T) (hh : n+l ≤ H)
    (hz : (T:ℝ)/2 + l + 5*e.misses H l + e.lacks H W +
       visits (m.bad l n J) e l H W ≤ U) :
    m.yieldRate d * K * n * T ≤
      total (fun a i => e.wages a l H W n i δ K R J) U := by
  have ha := e.win_total ht (by omega : n ≤ W) hh J
  have hb := sum_le_sum (s:=range U) (fun i _ => e.yield_day h hw hd hk hr H i)
  rw [← mul_sum,← mul_sum] at hb
  have hx : (T:ℝ)/2 ≤ total (fun a i => pulse (e.Win a l H W n i J)) U := by
    linarith only [hz,ha]
  have he := (mul_le_mul_of_nonneg_left hx (mul_nonneg
    (mul_nonneg m.gain_pos.le (Nat.cast_nonneg K)) (Nat.cast_nonneg n))).trans hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^d*4)
  apply le_trans _ he
  rw [yieldRate]
  exact le_of_eq (by field_simp;ring)

end Book
end World
end WeakEmbeddings
