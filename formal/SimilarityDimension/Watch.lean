import SimilarityDimension.Alarm
import SimilarityDimension.Matching
import DiagonalDimension.Past

/-! Disintegration by the unique length of the backward first passage. -/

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

variable {N M b ℓ : ℕ}

def tailAt (k : ℕ) (x : W A M) := List.ofFn (readBlock D.dummy 0 k x)

lemma tail_cat (x : W A ℓ) (y : W A k) : D.tailAt k (cat (x,y)) = List.ofFn y := by
  apply congrArg List.ofFn
  funext i
  rw [readBlock_at _ (by omega)]
  have h : (⟨ℓ+k-(k+0)+i.val,by omega⟩ : Fin (ℓ+k)) = Fin.natAdd ℓ i :=
    Fin.ext (by simp)
  rw [h]
  simp [cat]

lemma tail_suffix (x : W A M) (h : k ≤ M) : D.tailAt k x <:+ List.ofFn x := by
  obtain ⟨ℓ,rfl⟩ : ∃ ℓ, M = ℓ+k := ⟨M-k,by omega⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv ℓ k).surjective x
  change D.tailAt k (cat (u,v)) <:+ List.ofFn (cat (u,v))
  rw [D.tail_cat,cat,List.ofFn_fin_append]
  exact List.suffix_append _ _

lemma tail_length (x : W A M) (k : ℕ) : (D.tailAt k x).length = k := List.length_ofFn

lemma tail_given {z : List A} (x : W A M) (h : z <:+ List.ofFn x) :
    D.tailAt z.length x = z := by
  have he := D.tail_suffix x (show z.length ≤ M by simpa using h.length_le)
  exact (List.suffix_of_suffix_length_le he h (D.tail_length _ _).le).eq_of_length_le
    (D.tail_length _ _).ge

def space (M n b : ℕ) (t : ℝ) := 0 < t ∧ t+D.gap n b ≤ M*D.low

lemma watch_one (h : D.space M n b t) (x : W A M) :
    ∑ k ∈ range (M-(n+b)+1), mark (D.Crossing t (D.tailAt k x)) = 1 := by
  have hg : 0 ≤ D.gap n b := mul_nonneg (by positivity) D.high_pos.le
  obtain ⟨z,hz,hc⟩ := D.cross_exists (show t ≤ D.elapsed (List.ofFn x)
    by rw [elapsed_word];linarith [D.low_le x,h.2])
  have hl : z.length+n+b ≤ M := by
    have h₁ := D.cross_upper h.1 hc
    have h₂ := (D.elapsed_bounds z).1
    have h₃ := mul_le_mul_of_nonneg_left D.low_high
      (show (0:ℝ) ≤ n+(b:ℝ) by positivity)
    have h₄ := h.2
    unfold gap at h₄
    have he : (↑(z.length+n+b):ℝ)*D.low ≤ M*D.low := by push_cast; linarith
    exact Nat.cast_le.mp (le_of_mul_le_mul_right he D.low_pos)
  rw [sum_eq_single_of_mem z.length (mem_range.mpr (by omega)),D.tail_given x hz,mark_true hc]
  intro k hk hn
  rw [mem_range] at hk
  exact mark_false (fun hh => hn ((D.tail_length x k).symm.trans
    (congrArg List.length (D.cross_unique (D.tail_suffix x (by omega : k ≤ M)) hz hh hc))))

def watch (t : ℝ) (k : ℕ) (f : W A M → ℝ) :=
  mean (D.law M) (fun x => mark (D.Crossing t (D.tailAt k x))*f x)

theorem watch_all (h : D.space M n b t) (f : W A M → ℝ) :
    ∑ k ∈ range (M-(n+b)+1), D.watch t k f = mean (D.law M) f := by
  unfold watch
  rw [←mean_sum]
  exact mean_eq _ fun x _ => by rw [←sum_mul,D.watch_one h,one_mul]

end SIFS

end SimilarityDimension
