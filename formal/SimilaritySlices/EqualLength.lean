import SimilarityDimension.QuotientEntropy

/-! From injectivity in each fixed length to injectivity on all finite words. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

lemma equal_length (ho : ∀ n, Function.Injective (D.F (n:=n))) {u v : List A}
    (hl : u.length = v.length) (he : ∀ x : E, u.foldr D.letter x = v.foldr D.letter x) :
    u = v := by
  have h (n : ℕ) : ∀ a b : W A n,
      (∀ x, (List.ofFn a).foldr D.letter x = (List.ofFn b).foldr D.letter x) →
      List.ofFn a = List.ofFn b := by
    intro a b hh
    simp only [eval_word] at hh
    rw [ho n (funext hh : D.F a = D.F b)]
  have hm : ∀ n m, n = m → ∀ (a : W A n) (b : W A m),
      (∀ x, (List.ofFn a).foldr D.letter x = (List.ofFn b).foldr D.letter x) →
      List.ofFn a = List.ofFn b := by
    rintro n _ rfl
    exact h n
  simpa only [List.ofFn_get] using hm _ _ hl u.get v.get (by simpa only [List.ofFn_get] using he)

lemma strict_word (u : List A) (x y : E) :
    ‖u.foldr D.letter x - u.foldr D.letter y‖ ≤ ‖x-y‖ ∧
    (0 < ‖x-y‖ → u ≠ [] → ‖u.foldr D.letter x - u.foldr D.letter y‖ < ‖x-y‖) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.foldr_cons,D.letter_norm]
    have h := mul_le_mul_of_nonneg_left ih.1 (D.rpos a).le
    exact ⟨h.trans (mul_le_of_le_one_left (norm_nonneg _) (D.rlt a).le),
      fun hpos _ => h.trans_lt (mul_lt_of_lt_one_left hpos (D.rlt a))⟩

lemma no_extension [Nontrivial E] {u t : List A}
    (he : ∀ x : E, u.foldr D.letter x = (u++t).foldr D.letter x) : t = [] := by
  have hi : Function.Injective (fun x => u.foldr D.letter x) := by
    intro x y he'
    change u.foldr D.letter x = u.foldr D.letter y at he'
    have hh := D.F_dist u.get x y
    rw [←D.eval_word,←D.eval_word,List.ofFn_get,he',sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (D.Lne _)))
  have hz (x : E) : x = t.foldr D.letter x := hi (by simpa only [List.foldr_append] using he x)
  by_contra h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne E
  have ht := (D.strict_word t x y).2 (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) h
  rw [←hz,←hz] at ht
  exact lt_irrefl _ ht

theorem free_lists [Nontrivial E] (ho : ∀ n, Function.Injective (D.F (n:=n))) :
    Function.Injective (fun u : List A => fun x => u.foldr D.letter x) := by
  intro u v he
  have he' := congrFun he
  have hp : u++v = v++u := by
    refine D.equal_length ho (by simp [Nat.add_comm]) fun x => ?_
    simp only [List.foldr_append, he']
  rcases List.append_eq_append_iff.mp hp with ⟨t,ht,_⟩|⟨t,ht,_⟩
  · rw [ht] at he' ⊢
    rw [D.no_extension he', List.append_nil]
  · rw [ht] at he' ⊢
    rw [D.no_extension (fun z => (he' z).symm), List.append_nil]


end SIFS

end SimilarityDimension
