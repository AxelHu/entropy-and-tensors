import SimilarityDimension.Speed

/-! Minimal suffixes for an additive clock with bounded positive steps. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {u v w : List A}

def elapsed (w : List A) := -log (D.rat w)

@[simp] lemma elapsed_word (x : W A n) : D.elapsed (List.ofFn x) = D.ell x := rfl

@[simp] lemma elapsed_nil : D.elapsed [] = 0 := by simp [elapsed,rat]

lemma rat_pos (w : List A) : 0 < D.rat w := by
  induction w with
  | nil => simp [rat]
  | cons x w ih => exact mul_pos (D.rpos x) ih

lemma elapsed_cat (u w : List A) : D.elapsed (u++w) = D.elapsed u + D.elapsed w := by
  rw [elapsed,rat_append,log_mul (D.rat_pos _).ne' (D.rat_pos _).ne',neg_add]
  rfl

lemma elapsed_cons (a : A) (w : List A) : D.elapsed (a::w) = D.step a + D.elapsed w := by
  rw [elapsed,rat,log_mul (D.rpos _).ne' (D.rat_pos _).ne',neg_add]
  rfl

lemma elapsed_bounds (w : List A) :
    w.length*D.low ≤ D.elapsed w ∧ D.elapsed w ≤ w.length*D.high := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [elapsed_cons,List.length_cons]
    push_cast
    constructor <;> linarith [D.steps a]

lemma elapsed_mono (h : u <:+ w) : D.elapsed u ≤ D.elapsed w := by
  obtain ⟨z,rfl⟩ := h
  rw [elapsed_cat]
  exact le_add_of_nonneg_left ((mul_nonneg (Nat.cast_nonneg _) D.low_pos.le).trans
    (D.elapsed_bounds z).1)

def Crossing (t : ℝ) (u : List A) : Prop :=
  t ≤ D.elapsed u ∧ ∀ v : List A, v <:+ u → v ≠ u → D.elapsed v < t

theorem cross_exists (h : t ≤ D.elapsed w) : ∃ u, u <:+ w ∧ D.Crossing t u := by
  induction w with
  | nil => exact ⟨[],List.suffix_refl _,h,fun v hv hn =>
      (hn (hv.eq_of_length_le (by simp))).elim⟩
  | cons a w ih =>
    have hs : w <:+ a::w := ⟨[a],rfl⟩
    by_cases hw : t ≤ D.elapsed w
    · obtain ⟨u,hu,hc⟩ := ih hw
      exact ⟨u,hu.trans hs,hc⟩
    refine ⟨_,List.suffix_refl _,h,fun v hv hn => ?_⟩
    have hh := fun e => hn (hv.eq_of_length_le e)
    exact (D.elapsed_mono (List.suffix_of_suffix_length_le hv hs (by simp at hh; omega))).trans_lt
      (lt_of_not_ge hw)

lemma cross_unique (h : u <:+ w) (e : v <:+ w) (hu : D.Crossing t u)
    (hv : D.Crossing t v) : u = v := by
  by_contra he
  rcases List.suffix_or_suffix_of_suffix h e with r|r
  · exact hu.1.not_gt (hv.2 u r he)
  exact hv.1.not_gt (hu.2 v r (Ne.symm he))

lemma cross_upper (ht : 0 < t) (hu : D.Crossing t u) : D.elapsed u < t+D.high := by
  cases u with
  | nil => rw [elapsed_nil];linarith [D.high_pos]
  | cons a w =>
    have hh := hu.2 w ⟨[a],rfl⟩ (by simp)
    rw [elapsed_cons]
    linarith [D.steps a]

lemma past_cross (h : v <:+ w) (e : u <:+ w) (hu : D.Crossing t u)
    (hv : D.elapsed u ≤ D.elapsed v) : u <:+ v := by
  rcases List.suffix_or_suffix_of_suffix e h with r|r
  · exact r
  by_cases he : v = u
  · subst v; exact List.suffix_refl _
  exact ((hu.2 v r he).not_ge (hu.1.trans hv)).elim

end SIFS

end SimilarityDimension
