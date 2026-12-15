import WeakEmbeddings.Reach

/-! Boundary failures have a bounded increasing potential as the lag grows. -/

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


def C (m : World E F A) := m.reachRadius + m.D/m.b

lemma Cpos (m : World E F A) : 0 < m.C := add_pos m.radius_pos (div_pos m.dp m.bp)

lemma pages (e : m.Book θ T B) : (univ : Finset (Page B T)).Nonempty :=
  ⟨(⟨0,e.many⟩,fun _ => false),mem_univ _⟩

namespace Book
variable (e : m.Book θ T B)

def exposure (a : Page B T) (i d : ℕ) :=
  profile m.Y e.y e.out a i (e.y a) (m.C*m.level θ e.scale i) d

def total (f : Page B T → ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, av univ (fun a => f a i)

def barriers (d : ℕ) := total (fun a i => e.exposure a i d) T

def misses (H l : ℕ) := total (fun a i => pulse (¬e.gap a i H l)) T

lemma exposure_failure (a : Page B T) (hi : i ≤ T) (hl : l ≤ H) :
    pulse (¬e.gap a i H l) ≤ e.exposure a i H - e.exposure a i l := by
  have h : e.exposure a i l ≤ e.exposure a i H := profile_mono _ _ _ _ _ _ _ hl
  rw [pulse]
  split
  · rename_i hn
    by_contra! hh
    apply hn
    apply profile_guard (x:=e.y a) (d:=m.C*m.level θ e.scale i) hl
    · rw [dist_comm]
      apply (add_le_add_right (e.seed_bound a hi) _).trans
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left (e.band.lev i).1 m.Cpos.le
    exact (sub_lt_iff_lt_add'.mp hh)
  exact sub_nonneg.mpr h

lemma misses_le (hl : l ≤ H) : e.misses H l ≤ e.barriers H - e.barriers l := by
  unfold misses barriers total
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  rw [← av_sub]
  exact av_le (fun a _ => e.exposure_failure a (mem_range.mp hi).le hl)

lemma barriers_nn (d : ℕ) : 0 ≤ e.barriers d := by
  unfold barriers total
  apply sum_nonneg
  intro i _
  exact av_nonneg fun _ _ => Nat.cast_nonneg _

lemma barriers_bound [Fintype A] {M : ℕ} (hc : ClusterAt m.ψ m.Y m.C M)
    (d : ℕ) : e.barriers d ≤ 2*(M:ℝ)*T := by
  unfold barriers total
  conv_rhs => rw [mul_comm _ (T:ℝ),← nsmul_eq_mul,← card_range T,← sum_const]
  apply sum_le_sum
  intro i hi
  apply av_bound (pages e)
  intro a _
  exact profile_bound e.reads m.dst e.band.anti
    (mem_range.mp hi).le (e.band.lev_pos _) a hc d

end Book
end World
end WeakEmbeddings
