import DiagonalDimension.LawMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Finite Bernoulli words and their splitting equivalence. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

abbrev W (A : Type*) (n : ℕ) := Fin n → A
abbrev words (μ : Law A) (n : ℕ) := iid (Fin n) μ

def cat (u : W A m × W A n) : W A (m+n) := Fin.append u.1 u.2

variable (μ : Law A)

lemma maps_cat (m n : ℕ) :
    maps (indep (words μ m) (words μ n)) (words μ (m+n)) cat := by
  apply maps_equiv _ _ (Fin.appendEquiv m n)
  intro w
  change (∏ i, μ.p (w.1 i)) * (∏ i, μ.p (w.2 i)) = ∏ i, μ.p (Fin.append w.1 w.2 i)
  rw [Fin.prod_univ_add]
  simp

lemma maps_entry (i : Fin n) : maps (words μ n) μ (fun w => w i) :=
  fun f => iid_one μ f i

lemma mean_entries (f : A → ℝ) (n : ℕ) :
    mean (words μ n) (fun w => ∑ i, f (w i)) = n * mean μ f := by
  rw [mean_sum]
  simp [fun i => maps_entry μ i f]

lemma words_pos (hp : ∀ a, 0 < μ.p a) (x : W A n) : 0 < (words μ n).p x :=
  prod_pos (s:=univ) fun i _ => hp (x i)

lemma H_id (ν : Law A) : ν.H id = mean ν (fun x => -Real.log (ν.p x)) := by
  rw [H_mean]
  refine mean_eq _ fun x _ => ?_
  have h : cell id x = {x} := by ext; simp
  change -Real.log (ν.mass (cell id x)) = _
  rw [h,mass,sum_singleton]

lemma words_H (hp : ∀ a, 0 < μ.p a) (n : ℕ) :
    (words μ n).H id = n * μ.H id := by
  rw [H_id,H_id,←mean_entries]
  refine mean_eq _ fun w _ => ?_
  change -Real.log (∏ i, μ.p (w i)) = _
  rw [Real.log_prod (fun i _ => (hp (w i)).ne'),sum_neg_distrib]

end DiagonalDimension
